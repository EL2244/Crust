import Refine.MoulinHelpedSealed.Proof.OnlineWire
/-! # A reply in an online phase, read by the process and by the session model -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Refine.Helped.Sign
open Refine.Helped (RoundOk FitsPiece isListed mem_olds echo_entry keepers_plain listed_eq listed_none bytes_pack bytes_eq cut_ps piece_fits find_piece handed_spread handed_own split_cut)
namespace Online
variable {F : Fixed G V} {c : Sessions.Phase G} {H : Here G} {v : Dig} {m : Outgoing G OutputShares} {e : ℕ} {f : MoulinHelped.Field G} {w : String} {x : Bool × ℕ}
  {y p : Bytes} {z : Cut G}
theorem ofFn_block {n : ℕ} {u : Bytes} (h : u.length = n) : List.ofFn (block n u 0) = u :=
  List.ext_getElem (by simp [h]) fun k _ b => by simp [block, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b]
theorem cut_unpack (x : Bool × ℕ) (u : Vals) : unpack [x] (pack [x] u) = cut (span x) (unpack [x] (pack [x] u)) := by
  rw [Byte.unpack_pack, span_one]; funext k; simp only [cut]; split_ifs <;> rfl
theorem pack_unpack (x : Bool × ℕ) (u : Vals) : pack [x] (unpack [x] (pack [x] u)) = pack [x] u := by rw [Byte.unpack_pack, Byte.pack_cut]
theorem source (h : Beside F c H v m) (hn : Named H f w x) (j) : j ∈ f.sources H.l.task H.l.party ↔ j ∈ H.l.task.parties ∧ j ≠ F.i := by
  have e : f.sources H.l.task H.l.party = (f.senders H.l.task).filter (H.l.party ∈ f.targets H.l.task ·) := by
    rcases hn.kind with ⟨Φ, rfl, p⟩ | ⟨n, rfl, rfl⟩ <;> rfl
  rw [e, List.mem_filter, (hn.targets j).1, (hn.targets j).2, decide_eq_true_eq, (nodup_list _).mem_erase_iff, h.party.2, mem_olds, mem_olds]
  exact and_congr_right fun _ => ⟨fun u => u.1.symm, fun u => ⟨u.symm, h.mem⟩⟩
/-- What the tag of j covers in the reply. -/
def covered (z : Cut G) (f : MoulinHelped.Field G) (j : Party G) : Bytes := match f with
  | .batched .. => (z.pieceOf f j).take ((z.pieceOf f j).length - 32) | _ => z.bytes j
variable (h : Beside F c H v m) (hn : Named H f w x) (ok : RoundOk H.l) (hc : H.l.cut y p = some z) (sp : H.spread = true ↔ isSpread f)
include h hn ok hc sp
theorem lst_at {j} (hj : j ∈ H.l.task.parties) (ne : H.spread = true → j ≠ F.i) : let l := (H.landingAt F.X z y).lst j
    l = cut (span x) l ∧ pack [x] l = covered z f j := by
  have hf : f ∈ H.l.fields := hn.fields ▸ List.mem_singleton_self _
  rcases hn.kind with ⟨Φ, rfl, q⟩ | ⟨n, rfl, rfl⟩
  · have s : H.spread = false := by simpa [isSpread] using sp
    obtain ⟨u, eu⟩ := bytes_pack ok hc hf rfl nofun (j := j) (mem_olds.2 hj)
    have e : (H.landingAt F.X z y).lst j = unpack Φ (z.bytes j) := by
      simp only [Here.landingAt, s, Bool.false_eq_true, if_false]
      exact (Refine.Helped.list_eq ok hc (l' := H.linkAt F.X z y) rfl _ _ _ hf rfl (mem_olds.2 hj)).trans (by rw [echo_entry])
    rw [echo_entry] at eu
    have len : MoulinHelped.Form.span Φ = span x := by simpa [echo_entry, isSpread] using hn.spans
    dsimp only
    rw [e, show covered z (.echo w _ _ Φ) j = z.bytes j from rfl, eu, Byte.unpack_pack, len]
    exact ⟨by funext k; simp only [cut]; split_ifs <;> rfl, by rw [← span_one, Byte.pack_cut, q]⟩
  · have s : H.spread = true := by simpa [isSpread] using sp
    have hs := (source h hn j).2 ⟨hj, ne s⟩
    obtain ⟨u, t, eu, lt⟩ := piece_fits ok hc hf hs
    have e : (H.landingAt F.X z y).lst j = unpack [(n.1, H.l.task.groups n.2)] (z.pieceOf (.batched w n) j) := by
      simp only [Here.landingAt, s, if_true]
      exact handed_spread ok hc rfl rfl hf hs
    dsimp only
    change _ = pack [(n.1, H.l.task.groups n.2)] u ++ t at eu; change t.length = 32 at lt
    rw [e, covered, eu, Byte.unpack_append, List.length_append, lt, Nat.add_sub_cancel, List.take_left' rfl]
    exact ⟨cut_unpack .., pack_unpack ..⟩
theorem tag_at {j} (hj : j ∈ H.l.task.parties) (ne : j ≠ F.i) :
    j ∈ H.spoiledAt F.X z ↔ List.ofFn (tagIn z j) ≠ H.tagAt F.X w j F.i (covered z f j) := by
  have hf : f ∈ H.l.fields := hn.fields ▸ List.mem_singleton_self _
  have hs := (source h hn j).2 ⟨hj, ne⟩
  have fp : z.ps.find? (fun y => y.1.2 = j ∧ (y.1.1 matches .echo .. ∨ y.1.1 matches .batched ..)) = some ((f, j), z.pieceOf f j) :=
    find_piece ok hc hf hs (fun f' a b => absurd (by simpa [hn.fields] using a) b) fun i y => by
      rcases hn.kind with ⟨Φ, rfl, q⟩ | ⟨n, rfl, rfl⟩ <;> simp
  have l32 : 32 ≤ (z.pieceOf f j).length ∧ (¬ isSpread f → (z.pieceOf f j).length = 32) := by
    rw [(piece_fits ok hc hf hs).length]
    rcases hn.kind with ⟨Φ, rfl, q⟩ | ⟨n, rfl, rfl⟩ <;> simp [Field.pieceAt, Field.piece, MoulinHelped.Form.size, isSpread]
  have tg : List.ofFn (tagIn z j) = (z.pieceOf f j).drop ((z.pieceOf f j).length - 32) := by
    rw [tagIn]; erw [fp]; exact ofFn_block (by rw [List.length_drop]; dsimp only; omega)
  rw [h.party.2] at hs
  rw [tg, Here.spoiledAt, List.mem_toFinset, List.mem_map, cut_ps ok hc, hn.fields, h.party.2]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨i, -, rfl⟩, b⟩, rfl⟩
    rcases hn.kind with ⟨Φ, rfl, q⟩ | ⟨n, rfl, rfl⟩
    · rw [l32.2 (by simp [isSpread])]; simpa [covered] using b
    · simpa [covered] using b
  · refine fun b => ⟨_, ⟨⟨j, hs, rfl⟩, ?_⟩, rfl⟩
    rcases hn.kind with ⟨Φ, rfl, q⟩ | ⟨n, rfl, rfl⟩
    · rw [l32.2 (by simp [isSpread])] at b; simpa [covered] using b
    · simpa [covered] using b
theorem lst_out {j} (hj : j ∉ H.l.task.parties) : (H.landingAt F.X z y).lst j = 0 := by
  rcases hn.kind with ⟨Φ, rfl, q⟩ | ⟨n, rfl, rfl⟩
  · have s : H.spread = false := by simpa [isSpread] using sp
    simp only [Here.landingAt, s, Bool.false_eq_true, if_false]
    exact Refine.Helped.list_zero ok hc _ _ _ fun f' a _ b => hj (by rw [hn.fields, List.mem_singleton] at a; subst a; exact mem_olds.1 b)
  · have s : H.spread = true := by simpa [isSpread] using sp
    simp only [Here.landingAt, s, if_true]
    rw [Link.received, if_neg (by exact not_not.2 h.slots.1), if_neg (by exact fun (u : j = H.l.party) => hj (u ▸ h.party.2 ▸ h.mem)), List.find?_eq_none.2 fun a ha b => ?_]
    · rfl
    rw [cut_ps ok hc, hn.fields] at ha
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    exact hj ((of_decide_eq_true b).1 ▸ ((source h hn i).1 hi).1)
omit ok in
theorem entries_eq : F.D.wire.entries (faceAt c) F.i (H.l.last.entry F.i) y p = some ((H.landingAt F.X z y).lst, tagIn z) := by
  show entriesAt _ _ _ _ _ = _
  unfold entriesAt
  dsimp only
  have e (b) : ({ linkOf (faceAt c) F.i with last := b } : Link G).fields = [f] := (h.fields F.i).trans hn.fields
  rw [cut_same h, hc, e, if_neg (by rcases hn.kind with ⟨Φ, rfl, q⟩ | ⟨n, rfl, rfl⟩ <;> simp), Option.map_some, h.face.2.2.2]
  congr 2
  simp only [Here.landingAt]
  split
  · funext j
    simp only [Link.received, (link_parts _ _).1, (link_parts _ _).2, h.face.1, Here.linkAt, h.party.2, h.slots.1, ne_eq, not_true_eq_false, if_false]
    split
    · next u => rw [u]
    · rfl
  · simp only [(link_parts _ _).1, h.face.1]; rfl
theorem only_lst : Sealed.OnBytes.only H.l.task.parties (H.landingAt F.X z y).lst = (H.landingAt F.X z y).lst :=
  funext fun j => by unfold Sealed.OnBytes.only; split; exacts [rfl, (lst_out h hn ok hc sp ‹_›).symm]
omit h sp in
theorem common_eq : y = if isSpread f then [] else H.l.task.partyList.flatMap z.bytes := by
  obtain ⟨C, e, u, t⟩ := bytes_eq ok hc
  have hf : f ∈ H.l.fields := hn.fields ▸ List.mem_singleton_self _
  rw [e, hn.fields]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rcases hn.kind with ⟨Φ, rfl, q⟩ | ⟨n, rfl, rfl⟩
  · rw [(t _ hf rfl).1]; rfl
  · have := u _ hf
    rw [show Field.common H.l.task (.batched w n) = [] from rfl, List.forall₂_nil_left_iff] at this
    rw [this]; rfl
/-- The own listed bytes are those sent just when the own values are. -/
theorem own_iff (hb : H.l.last.entry F.i = cut (span x) (H.l.last.entry F.i)) (hq : H.lists = false → x = (false, 0) ∧ H.spread = false) :
    (H.lists = true ∧ (H.landingAt F.X z y).lst F.i ≠ H.l.last.entry F.i) ↔ ∃ u ∈ z.listed H.l.party, u.2 ≠ H.entryAt F.X H.l.last u.1 := by
  have hf : f ∈ H.l.fields := hn.fields ▸ List.mem_singleton_self _
  have la := lst_at h hn ok hc sp h.mem
  rcases hn.kind with ⟨Φ, rfl, q⟩ | ⟨n, rfl, rfl⟩
  · have s : H.spread = false := by simpa [isSpread] using sp
    obtain ⟨a, b⟩ := la (by simp [s])
    change _ = z.bytes F.i at b
    rw [h.party.2, listed_eq ok hc hf rfl (mem_olds.2 h.mem)]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Here.entryAt, echo_entry, q, h.party.2, ← b]
    refine ⟨fun u t => u.2 (Byte.pack_inj [x] _ _ (by rw [span_one]; exact a.symm) (by rw [span_one]; exact hb.symm) t), fun u => ⟨?_, fun t => u (by rw [t])⟩⟩
    by_contra t
    obtain ⟨rfl, -⟩ := hq (by simpa using t)
    exact u rfl
  · have s : H.spread = true := by simpa [isSpread] using sp
    rw [listed_none ok hc fun f' a b => by rw [hn.fields, List.mem_singleton] at a; subst a; cases b]
    have : (H.landingAt F.X z y).lst F.i = H.l.last.entry F.i := by
      simp only [Here.landingAt, s, if_true]; rw [← h.party.2]; exact handed_own (l' := H.linkAt F.X z y) h.slots.1 false
    simp [this]
omit hn sp in
/-- A reply that cuts is read, its list is its common part, and the tests of the run are those of H. -/
theorem reply_some (hs : Shape H e) (he : H.echo = H.l.task.parties) (hd : (faceAt c).depth = e) {k} (hw : c.wait = some k) :
    let u := (H.landingAt F.X z y).lst; let r := formed F.D (faceAt c) u
    F.D.wire.entries (faceAt c) F.i (H.l.last.entry F.i) y p = some (u, tagIn z) ∧ Sealed.OnBytes.only H.l.task.parties u = u ∧
      ¬ ((faceAt c).lists ∧ ¬ (faceAt c).spread ∧ F.D.wire.unlisted (faceAt c).task (faceAt c).depth (F.D.wire.listed (faceAt c) u) ≠ u) ∧
      r.1.aux = y.map (·.val) ∧ r.1.request = ([], []) ∧ (H.spread = false → r.1.list = u) ∧
      let t := Sessions.took c r.1 r.2 fun j e => okAt F v (faceAt c) j e (tagIn z j)
      match H.testAt F.X y p with
      | .error (a, some b) => ∃ j ∈ H.l.task.parties, a = .blame ∧ b = le 1 (G.point j) ∧ t = some (.inl (.complaint j))
      | .error (a, none) => a = .changed ∧ t = some (.inl .quiet)
      | .ok z' => z' = z ∧ t = some (.inr (k r.1 u)) := by
  obtain ⟨f, w, x, hn, cu, sp, -, hq, hl⟩ := hs.named
  intro u r
  obtain ⟨f1, -, f3, f4⟩ := h.face
  have ce := common_eq hn ok hc
  have pk {j} (hj : j ∈ H.l.task.partyList) (s : H.spread = false) : pack [x] (u j) = z.bytes j := by
    have := (lst_at h hn ok hc sp (mem_olds.1 hj) (by simp [s])).2
    rcases hn.kind with ⟨Φ, rfl, q⟩ | ⟨n, rfl, rfl⟩
    exacts [this, by simp [s, isSpread] at sp]
  have ls (a : H.lists = true) (s : H.spread = false) : F.D.wire.listed (faceAt c) u = y := by
    rw [ce, if_neg (by rw [← sp, s]; simp)]
    show List.flatMap _ _ = _
    rw [f1]
    refine List.flatMap_congr fun j hj => ?_
    dsimp only
    rw [h.fields, hn.fields, (hl a s).2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, echo_entry, pk hj s]
  have z0 (a : H.lists = false) : u = 0 ∧ y = [] := by
    obtain ⟨rfl, s⟩ := hq a
    refine ⟨funext fun j => ?_, ?_⟩
    · by_cases hj : j ∈ H.l.task.parties
      · exact (lst_at h hn ok hc sp hj (by simp [s])).1.trans (funext fun k => by simp [cut, span])
      · exact lst_out h hn ok hc sp hj
    · rw [ce, if_neg (by rw [← sp, s]; simp), List.flatMap_eq_nil_iff]
      exact fun j hj => by rw [← pk hj s]; rfl
  have rr : r.1.aux = y.map (·.val) ∧ r.1.request = ([], []) ∧ (H.spread = false → r.1.list = u) ∧ (if m.spread then r.2 false else r.1.list) = u := by
    simp only [r, formed, f3, f4, ← h.spread]
    cases s : H.spread
    · cases a : H.lists
      · simp [z0 a]
      · simp [ls a s]
    · rw [ce, if_pos (sp.1 s)]; simp
  refine ⟨entries_eq h hn hc sp, only_lst h hn ok hc sp, fun ⟨a, s, ne⟩ => ne ?_, rr.1, rr.2.1, rr.2.2.1, ?_⟩
  · rw [f3] at a; rw [f4, Bool.not_eq_true] at s
    rw [ls a s, f1, hd]
    have sz {j} (hj : j ∈ H.l.task.partyList) : (z.bytes j).length = MoulinHelped.Form.size [x] := by rw [← pk hj s, Byte.pack_length]
    have pos : 0 < #H.l.task.parties := Finset.card_pos.2 ⟨_, h.mem⟩
    have ly : y.length / #H.l.task.parties = MoulinHelped.Form.size [x] := by
      rw [ce, if_neg (by rw [← sp, s]; simp), List.length_flatMap, List.map_congr_left fun j hj => sz hj, List.map_const', List.sum_replicate, Task.partyList,
        Finset.length_sort, smul_eq_mul, Nat.mul_div_cancel_left _ pos]
    funext j
    show (if j ∈ _ then _ else _) = _
    split
    · next hj =>
      have hj' := mem_olds.2 hj
      have fm : (if e = 2 then (true, 8 * MoulinHelped.Form.size [x] / 23) else (false, 8 * MoulinHelped.Form.size [x] / 44)) = x := by
        rcases x with ⟨_ | _, n⟩
        · rw [if_neg (by simpa using (hl a s).1), size_p]
        · rw [if_pos ((hl a s).1.2 rfl), size_q]
      have pc : (y.drop (MoulinHelped.Form.size [x] * H.l.task.partyList.idxOf j)).take (MoulinHelped.Form.size [x]) = z.bytes j := by
        rw [ce, if_neg (by rw [← sp, s]; simp)]
        clear ly ce pk ls z0 rr
        generalize H.l.task.partyList = L at sz hj'
        induction L with
        | nil => cases hj'
        | cons b L ih =>
          have sb := sz (List.mem_cons_self ..)
          rw [List.flatMap_cons]
          by_cases q : b = j
          · subst q; rw [List.idxOf_cons_self, Nat.mul_zero, List.drop_zero, List.take_left' sb]
          · rw [List.idxOf_cons_ne _ q, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' sb]
            exact ih (fun t => sz (List.mem_cons_of_mem _ t)) ((List.mem_cons.1 hj').resolve_left (Ne.symm q))
      rw [ly, fm, pc, ← pk hj' s, Byte.unpack_pack, span_one]
      exact (lst_at h hn ok hc sp hj (by simp [s])).1.symm
    · exact (lst_out h hn ok hc sp ‹_›).symm
  · have oi := own_iff h hn ok hc sp (cu _ h.mem) hq
    have fl : ((m.echo.erase c.party).filter fun j => okAt F v (faceAt c) j (u j) (tagIn z j) = false) = (H.echo.erase H.l.party).filter (· ∈ H.spoiledAt F.X z) := by
      rw [← h.echo, h.party.1, h.party.2]
      refine Finset.filter_congr fun j hj => ?_
      obtain ⟨ne, hj⟩ := Finset.mem_erase.1 hj
      rw [he] at hj
      obtain ⟨a, b⟩ := lst_at h hn ok hc sp hj fun _ => ne
      rw [tag_at h hn ok hc sp hj ne, okAt, said_eq h hn j a, ← b, ← tag_eq h hn hj h.mem (if_neg ne).symm ne, decide_eq_false_iff_not, ne_eq, List.ofFn_inj]
    have at0 : H.l.task.attempts ≠ 0 := by
      have ok := h.sound.task
      obtain ⟨S, key, K, T, e⟩ := h.plain
      rw [e] at ok ⊢
      have : 4 ≤ K := ok.2.2.2.1
      show K ≠ 0; omega
    simp only [Sessions.took, hw, h.head, rr.2.2.2, Here.testAt, hc, ← h.lists, h.party.1]
    rw [h.party.1] at fl
    rw [fl]
    by_cases o : H.lists = true ∧ u F.i ≠ H.l.last.entry F.i
    · rw [if_pos o, if_pos (oi.1 o)]; exact ⟨rfl, rfl⟩
    rw [if_neg o, if_neg fun t => o (oi.2 t)]
    cases q : ((H.echo.erase H.l.party).filter (· ∈ H.spoiledAt F.X z)).min with
    | top => exact ⟨rfl, rfl⟩
    | coe j =>
      have hj := Finset.mem_of_mem_erase (Finset.mem_filter.1 (Finset.mem_of_min q)).1
      simp only [at0, if_false]
      exact ⟨j, he ▸ hj, trivial, by simp [Task.number, h.slots.2], rfl⟩
end Online
end Refine.MoulinHelpedSealed
