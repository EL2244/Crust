import Gyre.Party.Proof.HonestDefs
/-! # An honest batch: deliveries and rounds -/
noncomputable section
namespace Gyre.Party
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {K : Cast}

instance : Nonempty Member := ⟨replayed ⟨.keygen, ⟨0, 0, [], [], [], [], []⟩, none, 0, 0, false, none⟩ 0 ⟨[], [], [], [], 0, 0⟩ [] ⟨[], [], []⟩ []⟩
theorem Cast.Fine.nodup (h : K.Fine O) : K.L.Nodup := h.rise.imp ne_of_lt
theorem Cast.Fine.few (h : K.Fine O) : K.L.length ≤ 128 := by
  have := List.Nodup.length_le_of_subset h.nodup (l₂ := upTo 128) fun i hi => mem_upTo.2 ⟨(h.range i hi).1, (h.range i hi).2.1⟩
  simpa [upTo] using this
/-- A message as a frame. -/
def framed (k : ℕ) (m : Bytes) : Bytes := word k ++ word m.length ++ m
theorem length_word (n : ℕ) : (word n).length = 4 := by simp [word]
theorem length_framed (k : ℕ) (m : Bytes) : (framed k m).length = 8 + m.length := by simp [framed, length_word]; omega
/-- One frame with the next number. -/
theorem frames_cons (me : Option Identity) (n : ℕ) (x : Member) (last) {kind : Fin 256} {body : Bytes} (rest : Bytes)
    (hk : x.seen < 2 ^ 32 - 2) (hm : body.length < 2 ^ 32 - 1) {rep y}
    (h : { x with last := decide (rest = []) }.handle O H E Ends me kind.val body = .ok (rep, y)) :
    Member.frames O H E Ends me (n + 1) x last (framed x.seen (kind :: body) ++ rest) =
      Member.frames O H E Ends me n { y with seen := y.seen + 1 } (pure rep) rest := by
  generalize hb : framed x.seen (kind :: body) ++ rest = b
  have hl : b.length = 8 + (body.length + 1) + rest.length := by simp [← hb, length_framed]
  have e1 : number (b.take 4) = x.seen := by
    rw [← hb, framed, List.append_assoc, List.append_assoc, List.take_left' (length_word _), number_word (by omega)]
  have e2 : number (cut b 4 4) = body.length + 1 := by
    rw [← hb, framed, cut, List.append_assoc, List.append_assoc, List.drop_left' (length_word _), List.take_left' (length_word _),
      number_word (by simp; omega), List.length_cons]
  have e8 : (word x.seen ++ word (kind :: body).length).length = 8 := by simp [length_word]
  have e3 : cut b 8 (body.length + 1) = kind :: body := by
    rw [← hb, framed, cut, List.append_assoc, List.drop_left' e8, List.take_left' (by simp)]
  have e4 : b.drop (8 + (body.length + 1)) = rest := by rw [← hb, List.drop_left' (by simp [length_framed])]
  have e5 : decide (b.length = 8 + (body.length + 1)) = decide (rest = []) := by
    rw [hl, decide_eq_decide, ← List.length_eq_zero_iff]; omega
  obtain _ | ⟨a, l⟩ := b
  · simp at hl; omega
  rw [Member.frames]
  simp only [e1, e2, e3, e4, e5]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [List.headD_cons, List.tail_cons, h]
theorem frames_nil (me : Option Identity) (n : ℕ) (x : Member) (last) : Member.frames O H E Ends me n x last [] = (last, x) := by
  cases n <;> rfl
/-- A delivery of one new message. -/
theorem step_one {x : Member} {me : Identity} {kind : Fin 256} {body : Bytes} {Q : Bytes → Member → Prop} (hk : x.seen < 2 ^ 32 - 2)
    (hm : body.length < 2 ^ 32 - 1) (h : ∀ calls, ∃ rep y,
      { x with calls, last := true }.handle O H E Ends (some { me with fresh := O.hedge x.hedge calls }) kind.val body = .ok (rep, y) ∧ Q rep { y with seen := y.seen + 1 }) :
    ∃ rep y, x.step O H E Ends (some me) (framed x.seen (kind :: body)) = (.ok rep, y) ∧ Q rep y := by
  obtain ⟨rep, y, e, q⟩ := h ((x.calls + 1) % 2 ^ 64)
  refine ⟨rep, _, ?_, q⟩
  have := frames_cons (O := O) (H := H) (E := E) (Ends := Ends) _ (7 + (kind :: body).length) { x with calls := (x.calls + 1) % 2 ^ 64 }
    (throw .outOfTurn) [] hk hm e
  rw [List.append_nil, frames_nil] at this
  have hl : (framed x.seen (kind :: body)).length = 7 + (kind :: body).length + 1 := by rw [length_framed]; omega
  have ne : framed x.seen (kind :: body) ≠ [] := fun e => by simp [e] at hl
  simp only [Member.step, Option.map_some, if_neg ne, hl, this]
  rfl
/-- A delivery of two new messages. -/
theorem step_two {x : Member} {me : Identity} {kind kind' : Fin 256} {body body' : Bytes} {Q : Bytes → Member → Prop}
    (hk : x.seen < 2 ^ 32 - 3) (hm : body.length < 2 ^ 32 - 1) (hm' : body'.length < 2 ^ 32 - 1) (h : ∀ calls id, ∃ rep y,
      { x with calls, last := false }.handle O H E Ends (some id) kind.val body = .ok (rep, y) ∧ y.seen = x.seen ∧ ∃ rep' z,
      { y with seen := y.seen + 1, last := true }.handle O H E Ends (some id) kind'.val body' = .ok (rep', z) ∧
        Q rep' { z with seen := z.seen + 1 }) :
    ∃ rep y, x.step O H E Ends (some me) (framed x.seen (kind :: body) ++ framed (x.seen + 1) (kind' :: body')) = (.ok rep, y) ∧ Q rep y := by
  obtain ⟨rep, y, e, hy, rep', z, e', q⟩ := h ((x.calls + 1) % 2 ^ 64) { me with fresh := O.hedge x.hedge ((x.calls + 1) % 2 ^ 64) }
  refine ⟨rep', _, ?_, q⟩
  have n2 : framed (x.seen + 1) (kind' :: body') ≠ [] := fun e => by have := length_framed (x.seen + 1) (kind' :: body'); simp [e] at this
  have h1 := frames_cons (O := O) (H := H) (E := E) (Ends := Ends) (rep := rep) (y := y) (kind := kind) (body := body)
    (some { me with fresh := O.hedge x.hedge ((x.calls + 1) % 2 ^ 64) }) (14 + (kind :: body).length + (kind' :: body').length + 1)
    { x with calls := (x.calls + 1) % 2 ^ 64 } (throw .outOfTurn) (framed (x.seen + 1) (kind' :: body')) (by simp; omega) hm
    (by rw [decide_eq_false n2]; exact e)
  have h2 := frames_cons (O := O) (H := H) (E := E) (Ends := Ends) _ (14 + (kind :: body).length + (kind' :: body').length)
    { y with seen := y.seen + 1 } (pure rep) [] (by simp; omega) hm' e'
  rw [List.append_nil, frames_nil] at h2
  simp only [hy] at h1 h2
  have hl : (framed x.seen (kind :: body) ++ framed (x.seen + 1) (kind' :: body')).length =
      14 + (kind :: body).length + (kind' :: body').length + 1 + 1 := by rw [List.length_append, length_framed, length_framed]; omega
  have ne : framed x.seen (kind :: body) ++ framed (x.seen + 1) (kind' :: body') ≠ [] := fun e => by simp [e] at hl
  simp only [Member.step, Option.map_some, if_neg ne, hl, h1, h2]
  rfl
/-- After a message to members that have taken all others, the next delivery is this message. -/
theorem delivery_send {c : Lead} (hc : K.Calm c) (h : K.Caught c) (co : Bytes) (own : List Bytes) (m : Mode) {i : ℕ} (hi : i ∈ K.L) :
    delivery (c.send co own m).2 i = framed c.log.length (co ++ own.getD (K.L.idxOf i) []) := by
  have := h i hi
  simp only [delivery, Lead.send, Lead.place, List.length_append, List.length_singleton] at this ⊢
  rw [this]
  simp [Lead.frame, framed, hc.members]
theorem delivery_send_two {c d : Lead} (hc : K.Calm c) (h : K.Caught c) (co co' : Bytes) (own : List Bytes) (m m' : Mode)
    (hd : d.log = (c.send co own m).2.log ∧ d.seen = c.seen ∧ d.batch = c.batch ∧ d.members = c.members) {i : ℕ} (hi : i ∈ K.L) :
    delivery (d.send co' [] m').2 i = framed c.log.length (co ++ own.getD (K.L.idxOf i) []) ++ framed (c.log.length + 1) co' := by
  have := h i hi
  obtain ⟨h1, h2, h3, h4⟩ := hd
  simp only [delivery, Lead.send, Lead.place, List.length_append, List.length_singleton, h1, h2, h3] at this ⊢
  rw [this, show c.log.length + 1 + 1 - c.log.length = 2 by omega]
  simp [Lead.frame, framed, hc.members, h4, List.range'_succ, List.getElem?_append_left, List.getElem?_append_right]
theorem find_key {α : Type} (g : ℕ → α) {l : List ℕ} {i : ℕ} (hi : i ∈ l) :
    (l.map fun j => (j, g j)).find? (·.1 = i) = some (i, g i) := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    by_cases e : a = i
    · simp [e]
    · simp [e, ih ((List.mem_cons.1 hi).resolve_left (Ne.symm e))]
theorem findSome_key {α : Type} (g : ℕ → Option α) {l : List ℕ} {i : ℕ} (hi : i ∈ l) {b : α} (hb : g i = some b) :
    ((l.map fun j => (j, g j)).filter (·.1 = i)).findSome? (·.2) = some b := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    by_cases e : a = i
    · simp [e, hb]
    · simp only [List.map_cons, e, decide_false, List.filter_cons, Bool.false_eq_true, if_false]
      exact ih ((List.mem_cons.1 hi).resolve_left (Ne.symm e))
/-- A first byte that marks neither a lack nor an erased sharing. -/
def Plain (x : Task) (a : Fin 256) : Prop := a ≠ 13 ∧ (a = 7 → x.kind = .keygen)
theorem plain {x : Task} {a : Fin 256} (h : a ≠ 13 ∧ a ≠ 7) : Plain x a := ⟨h.1, fun e => absurd e h.2⟩
/-- The sorting of replies that are answers. -/
theorem sort_all {c : Lead} (hc : K.Calm c) (hl : 1 ≤ c.log.length) (b : ℕ → Bytes) (hb : ∀ i ∈ K.L, ∃ a r, b i = a :: r ∧ Plain K.x a) :
    ∃ d, K.Sorted c d ∧ c.sort O (K.L.map fun i => (i, some (b i))) = (K.L.map fun i => (i, b i), d) := by
  unfold Lead.sort
  generalize hF : (fun (x : Answers × Lead) (y : ℕ × Option Bytes) => _) = F
  have one : ∀ a (d : Lead) i, i ∈ K.L → (∀ k, d.away.getD k false = false) → d.task = K.x → ∃ sent log, log.length = d.log.length ∧ (∀ e ∈ log, ∃ e' ∈ d.log, e.common = e'.common ∧ e.own = e'.own) ∧
      F (a, d) (i, some (b i)) = (a ++ [(i, b i)], { d with seen := d.seen.set (d.place i) (d.log.length - 1 + 1), sent, log }) := by
    intro a d i hi ha ht
    obtain ⟨x, r, e, ne, n7⟩ := hb i hi
    have en : ¬ (x :: r = [7] ∧ d.task.kind ≠ .keygen) := fun h => h.2 (ht ▸ n7 (List.cons.inj h.1).1)
    rw [← hF]
    simp only [ha, Bool.false_eq_true, if_false, Option.getD_some, e, reduceCtorEq, List.head?_cons, Option.some.injEq, ne, and_false,
      Lead.Ended, en]
    refine ⟨_, _, ?_, fun e he => ?_, rfl⟩
    · split_ifs <;> simp
    · split_ifs at he
      · exact ⟨e, he, rfl, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
        refine ⟨d.log[k]'(by simpa using hk), List.getElem_mem _, ?_⟩
        rw [List.getElem_modify]; split_ifs <;> exact ⟨rfl, rfl⟩
  have all : ∀ l : List ℕ, (∀ i ∈ l, i ∈ K.L) → ∀ a (d : Lead), d.away = c.away ∧ d.task = K.x → d.batch = c.batch → d.log.length = c.log.length →
      d.seen.length = K.L.length → ∃ seen sent log, log.length = c.log.length ∧ seen.length = K.L.length ∧
      (∀ e ∈ log, ∃ e' ∈ d.log, e.common = e'.common ∧ e.own = e'.own) ∧
      (∀ k, d.seen.getD k 0 = c.log.length ∨ k ∈ l.map c.place → seen.getD k 0 = c.log.length) ∧
      (l.map fun i => (i, some (b i))).foldl F (a, d) = (a ++ l.map fun i => (i, b i), { d with seen, sent, log }) := by
    intro l
    induction l with
    | nil => exact fun _ a d _ _ h h' => ⟨d.seen, d.sent, d.log, h, h', fun e he => ⟨e, he, rfl, rfl⟩, fun k hk => by simpa using hk, by simp⟩
    | cons i l ih =>
      intro hm a d h1 h2 h3 h4
      obtain ⟨sent, log, e1, e0, e2⟩ := one a d i (hm i (by simp)) (h1.1 ▸ hc.away) h1.2
      obtain ⟨seen', sent', log', f1, f2, f0, f3, f4⟩ := ih (fun j hj => hm j (by simp [hj])) (a ++ [(i, b i)])
        { d with seen := d.seen.set (d.place i) (d.log.length - 1 + 1), sent, log } h1 h2 (e1.trans h3) (by simpa using h4)
      refine ⟨seen', sent', log', f1, f2, fun e he => (f0 e he).elim fun a ha => (e0 a ha.1).imp fun b hb =>
        ⟨hb.1, ha.2.1.trans hb.2.1, ha.2.2.trans hb.2.2⟩, fun k hk => f3 k ?_, by rw [List.map_cons, List.foldl_cons, e2, f4]; simp⟩
      have pl : d.place i = c.place i := by simp [Lead.place, h2]
      have lt : c.place i < d.seen.length := by
        rw [h4, Lead.place, hc.batch]; exact List.idxOf_lt_length_of_mem (hm i (by simp))
      by_cases e : k = c.place i
      · left; simp [e, pl, lt, h3]; omega
      · rcases hk with hk | hk
        · left; simpa [pl, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)] using hk
        · right; simpa [e] using hk
  obtain ⟨seen, sent, log, f1, f2, f0, f3, f4⟩ := all K.L (fun _ h => h) [] { c with lacking := [] } ⟨rfl, hc.task⟩ rfl rfl hc.seen
  refine ⟨{ c with seen, sent, log, lacking := [] }, ⟨rfl, f1, ⟨hc.task, hc.batch, hc.members, hc.side, hc.objections, hc.lied, hc.silent, hc.away, hc.behind, f2⟩,
    fun i hi => ?_, fun t => ⟨fun e he => by obtain ⟨a, ha, e1, e2⟩ := f0 e he; rw [e1, e2]; exact t.1 a ha, t.2⟩⟩, f4⟩
  exact (f3 _ (.inr (List.mem_map_of_mem hi))).trans f1.symm
theorem served_calm {c : Lead} (hc : K.Calm c) : c.served = K.L := by
  simp [Lead.served, hc.side, hc.members, -List.getD_eq_getElem?_getD, hc.lied, hc.behind]
theorem outgoing_calm {c : Lead} (hc : K.Calm c) : c.outgoing = K.L.map fun i => (i, delivery c i) := by
  simp [Lead.outgoing, hc.side, served_calm hc, -List.getD_eq_getElem?_getD, hc.away, delivery]
theorem Thin.roomy {c : Lead} (h : Thin c) (hl : c.log.length ≤ 2 ^ 20) : c.Roomy := by
  have := List.sum_le_card_nsmul (c.log.map fun e => 8 + e.common.length + (e.own.map List.length).sum) (2 ^ 40 - 1) fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; have := h.1 e he; omega
  rw [List.length_map, smul_eq_mul] at this
  exact ⟨by omega, by simp [h.2]⟩
theorem Thin.delivery {c : Lead} (h : Thin c) (hl : c.log.length ≤ 2 ^ 20) (i : ℕ) : (delivery c i).length < 2 ^ 62 := by
  have := List.sum_le_card_nsmul ((List.range' (c.seen.getD (c.place i) 0) (c.log.length - c.seen.getD (c.place i) 0)).map
      fun k => (c.frame k i).length) (2 ^ 40) fun x hx => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    unfold Lead.frame
    cases e : c.log[k]? with
    | none => simp
    | some e' =>
      have := h.1 e' (List.mem_of_getElem? e)
      have b : (e'.own.getD (c.members.idxOf i) []).length ≤ (e'.own.map List.length).sum := by
        rw [List.getD_eq_getElem?_getD]
        cases g : e'.own[c.members.idxOf i]? with
        | none => simp
        | some b => exact List.single_le_sum (by simp) _ (List.mem_map_of_mem (List.mem_of_getElem? g))
      simp only [Option.elim_some, List.length_append, length_word]; omega
  rw [List.length_map, List.length_range', smul_eq_mul] at this
  rw [Party.delivery, List.length_flatMap]; omega
/-- A round leaves a member alone, or delivers a short message to it. -/
theorem round_member (me : ℕ → Identity) (c : Lead) (xs : ℕ → Member) (i : ℕ) : let y := (round O H E Ends dec assemble me c xs).2.2 i
    y = xs i ∨ ∃ b : Bytes, b.length < 2 ^ 62 ∧ y = (Member.step O H E Ends { xs i with stored := none } (some (me i)) b).2 := by
  simp only [round]
  split_ifs with h
  · dsimp only
    cases e : c.outgoing.find? (·.1 = i) with
    | none => exact .inl rfl
    | some a => exact .inr ⟨a.2, h.2.1 a (List.mem_of_find?_eq_some e), rfl⟩
  · exact .inl rfl
theorem Thin.send {c : Lead} (h : Thin c) {co : Bytes} {own : List Bytes} (m : Mode) (hc : co.length ≤ 2 ^ 32) (hn : own.length ≤ 128)
    (ho : ∀ b ∈ own, b.length ≤ 2 ^ 32) : Thin (c.send co own m).2 := by
  refine ⟨fun e he => (List.mem_append.1 he).elim (h.1 e) fun he => ?_, h.2⟩
  obtain rfl := List.mem_singleton.1 he
  have := List.sum_le_card_nsmul (own.map List.length) (2 ^ 32) fun x hx => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact ho b hb
  rw [List.length_map, smul_eq_mul] at this
  dsimp only; omega
/-- A round in which all members answer. -/
theorem round_calm (hK : K.Fine O) {c : Lead} {xs : ℕ → Member} (hc : K.Calm c) (hl : 1 ≤ c.log.length ∧ c.log.length ≤ 2 ^ 20)
    (ht : Thin c) (hx : ∀ i ∈ K.L, (xs i).stored = none) (hm : c.mode ≠ .over)
    (hw : ¬ (c.mode = .running ∧ c.locked = true ∧ (c.plan = .stop ∨ ∃ k, c.plan = .ask k))) (rep : ℕ → Bytes) (y : ℕ → Member)
    (hs : ∀ i ∈ K.L, (xs i).step O H E Ends (some (K.me i)) (delivery c i) = (.ok (rep i), y i))
    (hr : ∀ i ∈ K.L, ∃ a b, (y i).stored.elim (rep i) (·.2) = a :: b ∧ Plain K.x a ∧ b.length < 2 ^ 39) :
    ∃ d ys, K.Sorted c d ∧ (∀ i ∈ K.L, ys i = y i) ∧
      let e := dispatch H E O Ends dec assemble d (K.L.map fun i => (i, (y i).stored.elim (rep i) (·.2)))
      round O H E Ends dec assemble K.me c xs = (e.1, e.2, ys) := by
  obtain ⟨d, hd, e⟩ := sort_all (O := O) hc hl.1 (fun i => (y i).stored.elim (rep i) (·.2)) fun i hi =>
    (hr i hi).imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1⟩
  replace hs : ∀ i ∈ K.L, Member.step O H E Ends { xs i with stored := none } (some (K.me i)) (delivery c i) = (.ok (rep i), y i) :=
    fun i hi => by rw [← hx i hi]; exact hs i hi
  refine ⟨d, fun i => (((c.outgoing.find? (·.1 = i)).map fun a => Member.step O H E Ends { xs i with stored := none } (some (K.me i)) a.2).map (·.2)).getD (xs i),
    hd, fun i hi => by simp only [outgoing_calm hc, find_key _ hi, Option.map_some, hs i hi, Option.getD_some], ?_⟩
  have inc : ∀ r : List (ℕ × Option Bytes), (K.L.map fun i => (i, ((r.filter (·.1 = i)).findSome? (·.2)).filter (· ≠ []))) =
      (K.L.map fun i => (i, some ((y i).stored.elim (rep i) (·.2)))) → c.incoming O H E Ends dec assemble r =
      dispatch H E O Ends dec assemble d (K.L.map fun i => (i, (y i).stored.elim (rep i) (·.2))) := by
    intro r hr
    unfold Lead.incoming
    rw [if_neg, if_neg]
    · simp only [served_calm hc, hr, e]
      have s1 : d.side = .none := hd.calm.side
      have s2 : d.lacking = [] := by rw [hd.eq]
      rw [if_neg (by simp [hc.side]), if_neg (by simp [s2]), if_neg (by simp [s1])]
      rfl
    · cases h : c.mode <;> simp_all
    · rintro ⟨h1, h2, h3⟩
      refine hw ⟨by cases h : c.mode <;> simp_all, h2, ?_⟩
      cases h : c.plan <;> simp_all
  simp only [round]
  rw [if_pos, inc]
  · refine List.map_congr_left fun i hi => congrArg _ ?_
    rw [outgoing_calm hc, List.map_map]
    obtain ⟨x, r, e, -⟩ := hr i hi
    refine Option.filter_eq_some_iff.2 ⟨findSome_key _ hi ?_, by simp [e]⟩
    simp only [find_key _ hi, Option.map_some, Option.bind_some, hs i hi]
    cases (y i).stored <;> rfl
  · refine ⟨ht.roomy hl.2, fun a ha => ?_, fun a ha => ?_⟩
    · rw [outgoing_calm hc] at ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact ht.delivery hl.2 i
    rw [outgoing_calm hc, List.map_map] at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, r, e, -, s⟩ := hr i hi
    simp only [Function.comp_def, find_key _ hi, Option.map_some, Option.bind_some, hs i hi]
    have : ((y i).stored.elim (Except.ok (rep i) : Except Abort Bytes).toOption (some ·.2)).getD [] = x :: r := by
      rw [← e]; cases (y i).stored <;> rfl
    rw [this, List.length_cons]; omega
theorem vouch_tags {i : ℕ} {y : Member} (hy : K.Is O i y) (V : Bytes) (Q : Plan Fq) (locked : Bool) (n kind : ℕ) (body : Bytes) (hk : kind ≠ 7) :
    (y.vouch O (K.run O i V Q locked n) kind body).1 = K.tags O i (K.stmt O V kind body) := by
  simp only [Member.vouch, Member.statement, Cast.run, Cast.got, Cast.tags, Cast.stmt, hy.me, hy.batch, if_neg hk,
    ← List.map_prod_left_eq_zip, List.filter_map, List.flatMap_map, Function.comp_def]
  refine List.flatMap_congr fun l hl => ?_
  have : l ≠ i := by simpa using (List.mem_filter.1 hl).2
  simp [this, Cast.tag]
/-- Arrival at a node that takes a message or ends the program. -/
theorem entered (_ : K.Fine O) {i : ℕ} {y : Member} {ap : Option Bytes} (hy : K.Is O i y) (ha : y.approved = ap)
    (hs : y.stored = none) (hl : y.last = true) {id : Identity} (V : Bytes) (P₀ P : Plan Fq) (locked : Bool)
    (shown : ℕ) (hsh : shownOn P locked shown ≤ 3) (req : Request) (hreq : ∀ v k, P = .sum v k → req = K.all)
    (hP : (∀ k, P ≠ .coin k) ∧ (∀ k, P ≠ .lock k) ∧ (∀ k, P ≠ .ask k) ∧ P ≠ .stop)
    (hid : ∀ rho t s1, P = .store rho t s1 → ∃ n, id = K.id O i n)
    (hid' : ∀ v k, P = .tell v k → ∃ n, id = K.id O i n := by first | exact fun _ _ _ => ⟨_, rfl⟩ | exact fun _ _ x => nomatch x) :
    let z := y.enter O E Ends (some id) req (K.run O i V P₀ locked shown) P
    K.Entered O E Ends i V P locked (shownOn P locked shown) (y.seen + 1) ap z.1 { z.2 with seen := z.2.seen + 1 } := by
  intro z
  have tags := fun Q n kind body hk => vouch_tags (O := O) hy V Q locked n kind body hk
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
  obtain ⟨p1, p2, p3, p4⟩ := hP
  cases P with
  | coin k => exact absurd rfl (p1 k)
  | lock k => exact absurd rfl (p2 k)
  | ask k => exact absurd rfl (p3 k)
  | stop => exact absurd rfl p4
  | sum v k =>
    obtain rfl := hreq v k rfl
    exact ⟨by simp only [z, Member.enter, Member.answerParts, hl, if_true]; rfl, ⟨h1, h2, h3, h4, h5, h6⟩, rfl, ha, hs, rfl⟩
  | echo k =>
    refine ⟨congrArg (4 :: ·) (tags (.echo k) shown _ _ ?_), ⟨h1, h2, h3, h4, h5, h6⟩, rfl, ha, hs, rfl⟩
    show (if locked then 3 else 1) ≠ 7
    split_ifs <;> omega
  | «show» v note k =>
    refine ⟨congrArg (5 :: pack v ++ ·) (tags (.show v note k) (shownOn (.show v note k) locked shown) _ _ ?_),
      ⟨h1, h2, h3, h4, h5, h6⟩, rfl, ha, hs, rfl⟩
    show (if locked then 3 + shownOn (.show v note k) locked shown else 2) ≠ 7
    split_ifs <;> omega
  | tell v k =>
    by_cases q : K.x.kind = .reshare
    · obtain ⟨n, rfl⟩ := hid' _ _ rfl
      simp only [z, Member.enter, Cast.Entered, if_pos q, if_pos (h1 ▸ q : y.task.kind = .reshare)]
      exact ⟨⟨n, by simp only [Option.elim_some, Member.give, h1, h2, h3, h5]; rfl⟩, ⟨h1, h2, h3, h4, h5, h6⟩, rfl, ha, hs, rfl⟩
    · simp only [z, Member.enter, Cast.Entered, if_neg q, if_neg (h1 ▸ q : ¬ y.task.kind = .reshare)]
      exact ⟨trivial, ⟨h1, h2, h3, h4, h5, h6⟩, rfl, ha, hs, rfl⟩
  | store rho t s1 =>
    refine ⟨rfl, ?_⟩
    simp only [z, Member.enter, h1, h2, h3, h5, hs]
    split_ifs
    · obtain ⟨n, rfl⟩ := hid _ _ _ rfl
      exact ⟨n, rfl⟩
    · rfl
end Gyre.Party
