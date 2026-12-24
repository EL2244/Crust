import Refine.MoulinMajorityFull.Proof.ReplayMet
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Again
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame.Road (Batch Fitted gots Same nonceAt differs lockAt)
variable {G : Setup} {X : Tables} {K : Kem} {t : MoulinMajority.Task G} {h : ByteBlame.RoundLog G} {i j : Party G} {parts : List Bytes}
  {n : ℕ} {l : Link G} {p : PreCommit G (PrepResult G)} {log : List Point} {I : Inquiry G}

def _root_.Refine.MoulinMajorityFull.Coordinator.Inquiry.seeds (t : MoulinMajority.Task G) (I : Inquiry G) (j : Party G) : List Bytes := seedsOf t j (I.disclosures j)
def _root_.Refine.MoulinMajorityFull.Coordinator.Inquiry.runs (t : MoulinMajority.Task G) (I : Inquiry G) (j a : Party G) : Bytes := if a ∈ t.partners j then keyOf t j (I.disclosures j) a else []
def _root_.Refine.MoulinMajorityFull.Coordinator.Inquiry.own (X : Tables) (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (I : Inquiry G) (j : Party G) : PartyState G := ownV X t h j (I.seeds t j) (I.runs t j)
structure Replays (X : Tables) (log : List Point) (t : MoulinMajority.Task G) (i : Party G) (parts : List Bytes) (h : ByteBlame.RoundLog G) (l : Link G)
    (p : PreCommit G (PrepResult G)) (I : Inquiry G) : Prop where
  (ok : G.Ok) (batch : Batch t) (chron : Chronicle X { bareLink t 0 i with parts := parts } h l p) (three : 3 ≤ h.length) (most : h.length ≤ lockAt t)
  (records : Logged X log { bareLink t 0 i with parts := parts } h I.log) (audited : Audited X log t h) (calm : ¬ Clash X log)
  (shown : ∀ j ∈ t.parties, Shown X log t h j (I.seeds t j) (I.runs t j))
theorem drop_take {L : List Bytes} (u : ∀ x ∈ L, x.length = 64) : ∀ q, (L.flatten.drop (64 * q)).take 64 = L.getD q [] := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have e := u x (by simp)
    rintro (_ | q)
    · simp [List.take_left' e]
    · rw [List.flatten_cons, show 64 * (q + 1) = x.length + 64 * q by omega, List.drop_length_add_append]
      exact ih (fun y m => u y (by simp [m])) q
theorem logged_head {L : Log G} {l₀} (R : Logged X log l₀ h L) (two : 2 ≤ h.length) : L.commons.headD [] = (h.map (·.2.2.1.common)).headD [] := by
  obtain ⟨n, hn, e, -⟩ := R.replies
  rw [e]
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases h <;> rfl
theorem log_nonce (hb : Batch t) (c : Chronicle X { bareLink t 0 i with parts := parts } h l p) (ne : 1 ≤ h.length) {L : Log G}
    (e : L.commons.headD [] = (h.map (·.2.2.1.common)).headD []) : (∀ j ∈ t.parties, L.nonce t j = nonceAt h j) ∧
      X.hashed "rid" (parts ++ sixties (L.commons.headD [])) = sidAt X h := by
  obtain ⟨y, u⟩ : ∃ g, h[0]? = some g := ⟨_, List.getElem?_eq_getElem ne⟩
  obtain ⟨a, b⟩ := c.nonces hb u
  obtain ⟨-, A, -⟩ := c.each hb u
  have hd : L.commons.headD [] = (t.partyList.map (nonceAt h)).flatten := by
    rw [e, ← a]; rcases h with _ | ⟨_, h⟩ <;> cases u; rfl
  have long : ∀ x ∈ t.partyList.map (nonceAt h), x.length = 64 := by simp only [List.mem_map]; rintro _ ⟨j, m, rfl⟩; exact (b j m).1
  refine ⟨fun j hj => ?_, ?_⟩
  · have := List.idxOf_lt_length_of_mem (Linking.Keep.mem_olds.2 hj)
    rw [Log.nonce, hd, drop_take long, List.getD_eq_getElem _ _ (by simpa using this), List.getElem_map, List.getElem_idxOf]
  · have len : (t.partyList.map (nonceAt h)).flatten.length = 64 * (t.partyList.map (nonceAt h)).length := by
      rw [List.length_flatten, List.map_congr_left long, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    rw [hd, sixties, len, show ∀ a, (64 * a + 63) / 64 = a from fun a => by omega, Road.pieces_flatten long, sidAt, u, Option.elim_some,
      sidV, if_pos (show y.1.n = 0 from A.n), A.parts, A.t, List.map_congr_left fun j m => (b j m).2]
def Meets (X : Tables) (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (I : Inquiry G) (j : Party G) (n : ℕ) : Prop :=
  ∀ e ∈ h[n]?, ∀ s k, (t.plan.party t j).after (gots (h.take n)) = .send s k → Same t j (s.body (I.own X t h j)) (e.2.1 j)
variable (R : Replays X log t i parts h l p I) (hj : j ∈ t.parties)
include R hj
theorem steps_eq : I.steps t K j = replayRun K t j parts (nonceAt h j) (I.seeds t j) (I.runs t j) := by
  rw [Inquiry.steps, R.records.parts, (log_nonce R.batch R.chron (by have := R.three; omega)
    (logged_head R.records (by have := R.three; omega))).1 j hj]; rfl
theorem met_at {e H s} (u : h[n]? = some e) (n1 : 1 ≤ n) (W : Waiting X K t parts (I.seeds t j) (I.runs t j) h j n e.1 H s) :
    (untagged (e.2.1 j) = msgV X H H.l.last ↔ Meets X t h I j n) ∧ (msgV X H H.l.last).length < 2 ^ 60 ∧
      (Meets X t h I j n → ∀ x ∈ e.2.1 j, j ∈ x.1.senders t → bareOf x = entryV X H H.l.last x.1) := by
  obtain ⟨F, A, -⟩ := R.chron.each R.batch u
  have lt := (List.getElem?_eq_some_iff.1 u).1
  have most := R.most
  have len : (h.take n).length = n := by rw [List.length_take]; omega
  have oct := octets_met R.ok R.batch R.chron R.most hj u n1 W (R.shown j hj) R.audited R.calm
  have hF : H.l.fields = e.1.fields := by rw [fields_of W.holds.attempts, fields_of A.attempts, W.holds.t', A.t, W.holds.n]
  have bf := before R.batch (n := n) (by omega)
  rw [← A.t, ← len, ← A.n, ← fields_of A.attempts, A.n, len] at bf
  obtain ⟨a, b⟩ := met_iff (W.holds.t'.trans A.t.symm) W.holds.party n1 hF (F.fitted.formed (A.t ▸ hj : j ∈ e.1.task.parties)) bf oct
    (A.t ▸ Linking.Keep.mem_olds.2 hj)
  obtain ⟨k, -, -, fl, -⟩ := W.go
  have m : Same e.1.task j H.l.last (e.2.1 j) ↔ Meets X t h I j n := by
    rw [A.t, body_eq R.ok R.batch R.chron hj u n1 W]
    refine ⟨fun v e' u' s' k' fl' => ?_, fun v => v e u s k fl⟩
    cases u.symm.trans u'; cases fl.symm.trans fl'; exact v
  exact ⟨a.trans m, msg_short R.ok R.batch R.chron R.most hj u n1 W oct, fun v => A.t ▸ b (m.2 v)⟩
theorem waits : ∀ n e, h[n]? = some e → (∀ q, 1 ≤ q → q < n → Meets X t h I j q) →
    ∃ H s, Waiting X K t parts (I.seeds t j) (I.runs t j) h j n e.1 H s
  | 0, _, u, _ => waiting_zero R.ok R.batch R.chron R.most hj u
  | n + 1, e', u', m => by
    obtain ⟨e, u⟩ : ∃ g, h[n]? = some g := ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 u').1; omega)⟩
    obtain ⟨H, s, W⟩ := waits n e u fun q a b => m q a (by omega)
    exact waiting_succ R.ok R.batch R.chron R.most hj u u' W fun z => (met_at R hj u (by omega) W).2.2 (m n (by omega) (by omega))
theorem lead_start {log'} : Lead X log' (onTape (I.steps t K j) []) fun _ y => y.2.out ≠ none := by
  obtain ⟨e, u⟩ : ∃ g, h[0]? = some g := ⟨_, List.getElem?_eq_getElem (by have := R.three; omega)⟩
  obtain ⟨H, s, W⟩ := waits (K := K) R hj 0 e u nofun
  obtain ⟨-, -, κ, -, -, rest, -⟩ := W.go
  refine lead_onTape ?_
  rw [steps_eq R hj]
  have := (rest []).1
  rw [List.append_nil] at this
  erw [this]; nofun
omit hj in
theorem own_nil {e} (u : h[n]? = some e) (z : n = 0 ∨ t.slots = 0 ∧ n ≠ 1) (j : Party G) : ownAt h j n = [] := by
  obtain ⟨F, A, -⟩ := R.chron.each R.batch u
  obtain ⟨w, g, w1, w2, -⟩ := F.word
  have lt := (List.getElem?_eq_some_iff.1 u).1
  have most := R.most
  have bf := before R.batch (n := n) (by omega)
  rw [← show e.1.fields = t.rounds.getD n [] by rw [fields_of A.attempts, A.t, A.n, List.length_take, min_eq_left lt.le]] at bf
  rw [ownAt, u, Option.elim_some, bareAt_eq (A.t ▸ R.batch) F.fitted w1 w2, bareOwn]
  refine List.flatMap_eq_nil_iff.2 fun ⟨f, q⟩ m => ?_
  have := bf f (List.fst_mem_of_mem_zipIdx m)
  cases f <;> first | rfl | exact this.elim | (simp only [Before] at this; omega) | simp [Road.pieceAt]
theorem private_at (lt : n + 1 < h.length) : (I.log.privates.getD n (fun _ => none) j).getD (if n = 1 then ownAt h j 1 else []) = ownAt h j n := by
  obtain ⟨c, hc, -, e⟩ := R.records.replies
  obtain ⟨y, u⟩ : ∃ g, h[n]? = some g := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have u' : (h.take c)[n]? = some y := by rw [List.getElem?_take_of_lt (by omega), u]
  rw [e, privatesOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, u']
  simp only [bareLink, Option.map_some, Option.getD_some, Nat.zero_add, hj, and_true]
  split_ifs with a b b
  · omega
  · obtain ⟨F, A, -⟩ := R.chron.each R.batch u
    obtain ⟨w, w1, w2⟩ := R.chron.view R.batch u
    have ln : y.1.n = n := by rw [A.n, List.length_take]; omega
    rw [ownAt, u, Option.elim_some, bareAt_eq (A.t ▸ R.batch) F.fitted w1 w2, A.t, ln, List.take_take, min_eq_left (by omega)]; rfl
  · rw [b]; rfl
  · exact (own_nil R u (by omega) j).symm
theorem lead_next {e log' own} (ho : (I.log.privates.getD n (fun _ => none) j).getD own = ownAt h j n) (u : h[n + 1]? = some e) (m : ∀ q, 1 ≤ q → q < n + 1 → Meets X t h I j q) (hl : log <:+ log') :
    Lead X log' (I.next t K j (tapeOf h j n) own (n + 2)) fun _ r =>
      r = (if Meets X t h I j (n + 1) then .met (untagged (e.2.1 j)) else .differs, tapeOf h j (n + 1)) := by
  obtain ⟨H, s, W⟩ := waits (K := K) R hj _ e u m
  obtain ⟨a, short, -⟩ := met_at R hj u (by omega) W
  obtain ⟨F, A, -⟩ := R.chron.each R.batch u
  obtain ⟨-, -, κ, -, -, rest, -⟩ := W.go
  have hF : H.l.fields = e.1.fields := by rw [fields_of W.holds.attempts, fields_of A.attempts, W.holds.t', A.t, W.holds.n]
  have lt := (List.getElem?_eq_some_iff.1 u).1
  have sent := R.records.sent.get (R.records.sent.length_eq ▸ lt) lt j
  simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.1 u).2, bareLink, hj, true_and] at sent
  have ex := (rest []).1
  rw [List.append_nil, ← steps_eq R hj] at ex
  unfold Inquiry.next
  have cm : I.log.commons.getD n [] = (h.map (·.2.2.1.common)).getD n [] := by
    obtain ⟨c, hc, e, -⟩ := R.records.replies
    rw [e, List.map_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]
  simp only [Nat.add_sub_cancel, Nat.add_one_sub_one, ho, cm, ← tapeOf_succ,
    List.getD_eq_getElem _ _ (show n + 1 < I.log.sent.length from R.records.sent.length_eq ▸ lt)]
  refine (lead_onTape (P := fun l y => log <:+ l ∧ y = (.stop, { taped [] with out := some (sends X H), stopped := true }))
    ⟨hl.trans (List.suffix_append ..), ex⟩).bind ?_
  rintro l₁ _ - ⟨h₁, rfl⟩
  have se : H.Sends ↔ ∃ f ∈ e.1.fields, j ∈ f.senders t := by rw [Here.Sends, hF, W.holds.party, W.holds.t']
  by_cases c : H.Sends
  · rw [if_pos (se.1 c)] at sent
    obtain ⟨d, hd, sent⟩ := sent
    simp only [sends, if_pos c, Option.mem_def.1 hd, if_neg short.not_ge]
    refine Lead.map ?_
    by_cases mt : Meets X t h I j (n + 1)
    · refine (lead_long _).mono fun _ d' _ v => ?_
      rw [if_pos mt, if_pos (v.1.unique (a.2 mt ▸ sent.1)), a.2 mt]
    · refine (bind_pure (compute _)) ▸ (lead_long _).bind fun l₂ d' h₂ v => ?_
      by_cases eq : d' = d
      · exact ((eq ▸ v).inj (sent.mono (h₁.trans h₂))).elim (fun e => (mt (a.1 e.symm)).elim) lead_clash
      · exact lead_pure (by rw [if_neg mt, if_neg eq])
  · rw [if_neg (mt se.2 c)] at sent
    have z : msgV X H H.l.last = [] := by
      rw [msgV, List.filter_eq_nil_iff.2 fun f hf v => c ⟨f, hf, of_decide_eq_true v⟩]; rfl
    have fm := F.fitted.formed (A.t ▸ hj : j ∈ e.1.task.parties)
    have z' : untagged (e.2.1 j) = [] := List.flatMap_eq_nil_iff.2 fun x hx => by
      have fi := fm.2 x hx
      rw [show sentForm e.1 j x.1 = [] from if_pos fun v => c (se.2 ⟨x.1, fm.1 ▸ List.mem_map_of_mem hx, A.t ▸ v⟩)] at fi
      obtain ⟨f, x⟩ := x; cases fi; cases f <;> rfl
    simp only [sends, if_neg c, sent]
    exact lead_pure (by rw [if_pos (a.1 (z'.trans z.symm)), z'])
end Refine.MoulinMajorityFull.Coordinator.Again
