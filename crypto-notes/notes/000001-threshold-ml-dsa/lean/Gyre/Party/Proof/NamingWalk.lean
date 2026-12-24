import Gyre.Party.Proof.NamingInv
import Gyre.Party.Proof.HonestFrames
/-! # Naming: what a delivery does to an honest member -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

variable {xs : ℕ → Member} {A : ℕ → Member → Prop} {i : ℕ}
/-- The three kinds of replies to a delivery of messages: a count, a lack, and a reply to the last message. -/
def World.Heard (w : World) (c : Lead) (M : Plan Two) (i : ℕ) (y z : Member) (b : Bytes) : Prop :=
  if c.away.getD (c.place i) false then b = 9 :: word y.seen ∧ z.seen = y.seen
  else (b = 13 :: word z.seen ∧ z.seen < c.log.length ∧ (msg c z.seen i).head? ∈ [some 5, some 6, some 9, some 7, some 10] ∧
      ∃ u coins err, bare u = bare z ∧ w.take i coins u (msg c z.seen i) = .error err ∧ (err = .tooFew ∨ err = .notApproved)) ∨
    z.seen = c.log.length ∧ ((∃ u, w.Walk c i y u ∧ w.Hop c i u b true z) ∨ w.Certifies c M i b) ∧ (¬ Waits c → w.Good c M i b)
section Member
variable {O : Oracles} {H E Ends} {x : Member} {me : Option Identity}
theorem frames_frame (n : ℕ) (last) {k : ℕ} {m : Bytes} (rest : Bytes) (hk : k < 2 ^ 32 - 2) (h0 : m ≠ []) (hm : m.length < 2 ^ 32) :
    Member.frames O H E Ends me (n + 1) x last (framed k m ++ rest) = if x.seen < k then (throw .malformed, x) else
      if k < x.seen then Member.frames O H E Ends me n x last rest else
      match { x with last := decide (rest = []) }.handle O H E Ends me (m.headD 0).val m.tail with
      | .ok (reply, y) => Member.frames O H E Ends me n { y with seen := y.seen + 1 } (pure reply) rest
      | .error e => (throw e, { x with last := decide (rest = []) }) := by
  generalize hb : framed k m ++ rest = b
  have := List.length_pos_iff.2 h0
  have hl : b.length = 8 + m.length + rest.length := by simp [← hb, length_framed]
  have e1 : number (b.take 4) = k := by
    rw [← hb, framed, List.append_assoc, List.append_assoc, List.take_left' (length_word _), number_word (by omega)]
  have e2 : number (cut b 4 4) = m.length := by
    rw [← hb, framed, cut, List.append_assoc, List.append_assoc, List.drop_left' (length_word _), List.take_left' (length_word _),
      number_word hm]
  have e8 : (word k ++ word m.length).length = 8 := by simp [length_word]
  have e3 : cut b 8 m.length = m := by rw [← hb, framed, cut, List.append_assoc, List.drop_left' e8, List.take_left' rfl]
  have e4 : b.drop (8 + m.length) = rest := by rw [← hb, List.drop_left' (length_framed ..)]
  have e5 : decide (b.length = 8 + m.length) = decide (rest = []) := by
    rw [hl, decide_eq_decide, ← List.length_eq_zero_iff]; omega
  obtain _ | ⟨a, l⟩ := b
  · simp at hl; omega
  rw [Member.frames]
  simp only [e1, e2, e3, e4, e5]
  rw [if_neg (by omega), if_neg (by omega)]
  exact if_congr (by omega) rfl rfl
theorem frames_attest (n : ℕ) (last) {k : ℕ} {m : Bytes} (hk : k = 2 ^ 32 - 1) (h0 : m ≠ []) (hm : m.length < 2 ^ 32) :
    Member.frames O H E Ends me (n + 1) x last (framed k m) = (x.attest O me m, x) := by
  generalize hb : framed k m = b
  have := List.length_pos_iff.2 h0
  have hl : b.length = 8 + m.length := by rw [← hb, length_framed]
  have e1 : number (b.take 4) = k := by rw [← hb, framed, List.append_assoc, List.take_left' (length_word _), number_word (by omega)]
  have e2 : number (cut b 4 4) = m.length := by
    rw [← hb, framed, cut, List.append_assoc, List.drop_left' (length_word _), List.take_left' (length_word _), number_word hm]
  have e3 : cut b 8 m.length = m := by rw [← hb, framed, cut, List.drop_left' (by simp [length_word]), List.take_length]
  obtain _ | ⟨a, l⟩ := b
  · simp at hl; omega
  rw [Member.frames]
  simp only [e1, e2, e3]
  rw [if_neg (by omega), if_pos hk]
theorem enter_seen (req) (P : Plan Fq) : ∀ r, (x.enter O E Ends me req r P).2.seen = x.seen := by
  induction P with
  | coin k ih => exact fun r => ih _ _
  | lock k ih => exact fun r => ih _
  | tell v k => intro r; unfold Member.enter; split <;> rfl
  | _ => exact fun r => rfl
theorem handle_seen {kind b rep y} (h : x.handle O H E Ends me kind b = .ok (rep, y)) : y.seen = x.seen := by
  have en {z : Member} {req r P} (e : z.enter O E Ends me req r P = (rep, y)) (s : z.seen = x.seen) : y.seen = x.seen := by
    rw [← s, ← enter_seen (O := O) (E := E) (Ends := Ends) (x := z) (me := me) req P r, e]
  have ok {a b : Bytes × Member} (e : (pure a : Reply) = .ok b) : a = b := Except.ok.inj e
  unfold Member.handle at h
  split at h
  · unfold Member.start at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first | exact en (ok h) rfl | (cases h <;> rfl)
  · unfold Member.test at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first | exact en (ok h) rfl | (cases h <;> rfl)
  · unfold Member.answer at h
    split at h
    all_goals first | exact en (ok h) rfl | (cases h <;> rfl)
  · unfold Member.answered at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first | exact en (ok h) rfl | (cases h <;> rfl)
  · split at h
    · unfold Member.run Member.answer at h
      simp only [bind, Except.bind, Option.elim] at h
      repeat' split at h
      all_goals first | exact en (ok h) rfl | (cases h <;> rfl)
    · repeat' split at h
      all_goals first | exact en (ok h) rfl | (cases h <;> rfl)
    · cases h
  · cases h
/-- Only these messages can lack tags or an approval. -/
theorem handle_lack {m : Bytes} {err} (h0 : m ≠ []) (h : x.handle O H E Ends me (m.headD 0).val m.tail = .error err)
    (he : err = .tooFew ∨ err = .notApproved) : m.head? ∈ [some 5, some 6, some 9, some 7, some 10] := by
  obtain ⟨k, b, rfl⟩ := List.exists_cons_of_ne_nil h0
  simp only [List.headD_cons, List.tail_cons, List.head?_cons] at h ⊢
  suffices k.val ∈ [5, 6, 9, 7, 10] by simp only [List.mem_cons, Option.some.injEq, Fin.ext_iff, List.not_mem_nil] at this ⊢; exact this
  generalize k.val = kind at h
  unfold Member.handle Member.start Member.test Member.answered Member.run Member.answer at h
  simp only [bind, Except.bind, Option.elim] at h
  rcases he with rfl | rfl <;> (repeat' split at h) <;>
    first | decide | (cases h; done) | (cases h; rename_i q; first | cases q | (split at q <;> cases q)) | simp_all
end Member
theorem frame_eq {k : ℕ} (hk : k < c.log.length) (i : ℕ) : c.frame k i = framed k (msg c k i) := by
  simp only [Lead.frame, msg, List.getElem?_eq_getElem hk, Option.elim_some, framed]
theorem msg_ne (hf : Firm w.O c) {k : ℕ} (hk : k < c.log.length) (i : ℕ) : msg c k i ≠ [] := by
  simp only [msg, List.getElem?_eq_getElem hk, Option.elim_some]
  exact fun e => (hf.log _ (List.getElem_mem hk)).1 (List.append_eq_nil_iff.1 e).1
theorem msg_short (hf : c.Framed) {k : ℕ} (hk : k < c.log.length) (i : ℕ) : (msg c k i).length < 2 ^ 32 := by
  simp only [msg, List.getElem?_eq_getElem hk, Option.elim_some]
  exact hf.2 _ (List.getElem_mem hk) _
theorem World.Walk.trans {x y z} (h : w.Walk c i x y) (h' : w.Walk c i y z) : w.Walk c i x z := by
  induction h' with
  | stay e s =>
    cases h with
    | stay e' s' => exact .stay (e.trans e') (s.trans s')
    | hop h1 h2 => exact .hop h1 ⟨h2.1, s.trans h2.2.1, let ⟨u, k, v, a, b, c, d⟩ := h2.2.2; ⟨u, k, v, a, b, c, e.trans d⟩⟩
  | hop _ h2 ih => exact .hop ih h2
/-- What the frames from number `j` on do to a member on the trail `S`. -/
theorem frames_walk (hF : Firm w.O c) (hf : c.Framed) {S : ℕ → Member → Prop} {G K : Bytes → Prop} (coins : Bytes) (y : Member)
    (h1 : ∀ k, k + 1 < c.log.length → w.Step i (S k) (msg c k i) (S (k + 1)) (fun _ => True) fun _ => False)
    (h2 : w.Step i (S (c.log.length - 1)) (msg c (c.log.length - 1) i) (S c.log.length) G K) :
    ∀ (n j : ℕ), j + n = c.log.length → ∀ fuel x last, n ≤ fuel → j ≤ x.seen → x.seen ≤ c.log.length → S x.seen (bare x) → w.Walk c i y x →
      (∀ s ∈ x.stored, ¬ Verified w.O w.x w.me i s.2) →
      let r := Member.frames w.O w.H w.E w.Ends (some { w.me i with fresh := coins }) fuel x last ((List.range' j n).flatMap (c.frame · i))
      r.2.seen ≤ c.log.length ∧ S r.2.seen (bare r.2) ∧ w.Walk c i y r.2 ∧
        (∀ s ∈ r.2.stored, Verified w.O w.x w.me i s.2 → x.seen < c.log.length ∧ r.2.seen = c.log.length ∧ K s.2) ∧
        ((x.seen = c.log.length ∧ r.1 = last) ∨ (∃ err, r.1 = .error err ∧ (err = .tooFew ∨ err = .notApproved →
            r.2.seen < c.log.length ∧ w.take i coins r.2 (msg c r.2.seen i) = .error err)) ∨
          ∃ b, r.1 = .ok b ∧ r.2.seen = c.log.length ∧ (∃ u, w.Walk c i y u ∧ w.Hop c i u b true r.2) ∧ (Verified w.O w.x w.me i b → G b)) := by
  intro n
  induction n with
  | zero =>
    intro j hj fuel x last _ a b s wk st
    simp only [List.range'_zero, List.flatMap_nil, frames_nil]
    exact ⟨b, s, wk, fun q hq v => absurd v (st q hq), .inl ⟨by omega, trivial⟩⟩
  | succ n ih =>
    intro j hj fuel x last hn a b s wk st
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have hk : j < c.log.length := by omega
    have := hf.1
    have em : decide ((List.range' (j + 1) n).flatMap (c.frame · i) = []) = decide (n = 0) := by
      rw [decide_eq_decide]
      cases n with
      | zero => simp
      | succ n => rw [List.range'_succ, List.flatMap_cons, frame_eq (by omega)]; simp [framed, word, List.range_succ]
    rw [List.range'_succ, List.flatMap_cons, frame_eq hk, frames_frame _ _ _ (by omega) (msg_ne hF hk i) (msg_short hf hk i), if_neg (by omega), em]
    split
    · exact ih (j + 1) (by omega) fuel x last (by omega) (by omega) b s wk st
    obtain rfl : j = x.seen := by omega
    split <;> rename_i e
    swap; · exact ⟨b, s, wk.trans (.stay rfl rfl), fun q hq v => absurd v (st q hq), .inr (.inl ⟨_, rfl, fun _ => ⟨hk, e⟩⟩)⟩
    rename_i rep z
    have zs : z.seen = x.seen := (handle_seen e :)
    have hop : w.Hop c i x rep (decide (n = 0)) { z with seen := z.seen + 1 } :=
      ⟨hk, by rw [zs], { x with last := decide (n = 0) }, coins, z, rfl, rfl, e, rfl⟩
    cases n with
    | zero =>
      have l : x.seen = c.log.length - 1 := by omega
      obtain ⟨s1, s2, s3⟩ := h2 { x with last := decide (0 = 0) } coins rep z (l ▸ s) (l ▸ e)
      have l' : z.seen + 1 = c.log.length := by omega
      simp only [List.range'_zero, List.flatMap_nil, frames_nil]
      exact ⟨l'.le, l' ▸ s1, .hop wk hop, fun q hq v => ⟨hk, l', (s3 q hq).elim (fun m => absurd v (st q m)) (· v)⟩, .inr (.inr ⟨rep, rfl, l', ⟨x, wk, hop⟩, s2 rfl⟩)⟩
    | succ n =>
      obtain ⟨s1, -, s3⟩ := h1 x.seen (by omega) { x with last := decide (n + 1 = 0) } coins rep z s e
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih (x.seen + 1) (by omega) fuel { z with seen := z.seen + 1 } (pure rep) (by omega) (by simp [zs])
        (by dsimp only; omega) (zs ▸ s1) (.hop wk hop) fun q hq v => (s3 q hq).elim (st q · v) (· v)
      exact ⟨a1, a2, a3, fun q hq v => ⟨hk, (a4 q hq v).2⟩, .inr (a5.resolve_left fun h => by have := h.1; dsimp only at this; omega)⟩
theorem delivered (hw : w.Fine) (h : w.Inv c xs M A) (hf : c.Framed) (hi : i ∈ c.members) (hC : i ∉ w.C) (hs : c.side ≠ .attest) {d}
    (hd : (i, d) ∈ c.outgoing) : c.behind.getD (c.place i) false = false ∧ w.Walk c i (xs i) (w.respond i (xs i) d).2 ∧
      w.Trail c M A i (w.respond i (xs i) d).2 ∧ (c.away.getD (c.place i) false = true → (w.respond i (xs i) d).2.seen = (xs i).seen) ∧
      ∀ b ∈ (w.respond i (xs i) d).1, Verified w.O w.x w.me i b → ¬ Waits c → w.Heard c M i (xs i) (w.respond i (xs i) d).2 b := by
  have hF := h.shape.tidy.toFirm
  unfold Lead.outgoing at hd
  rw [if_neg (by revert hs; cases c.side <;> simp)] at hd
  obtain ⟨j, hj, e⟩ := List.mem_map.1 hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  unfold Lead.served at hj
  rw [if_neg (by revert hs; cases c.side <;> simp)] at hj
  obtain ⟨sv, -, hb⟩ := of_decide_eq_true (List.mem_filter.1 hj).2
  have hb := Bool.eq_false_iff.2 hb
  obtain ⟨⟨S, t1, t2, t3, t4, t5, t6⟩, ct⟩ := h.member j hi hC hb
  refine ⟨hb, ?_⟩
  unfold World.respond Party.respond Member.step World.Heard
  clear hd e
  dsimp only [Option.map_some]
  by_cases aw : c.away.getD (c.place j) false = true
  · simp only [if_pos aw, List.length_nil, frames_nil, if_true, pure, Except.pure]
    exact ⟨.stay rfl rfl, ⟨S, t1, t2, t3, t4, t5, t6⟩, fun _ => trivial, fun b hb _ _ => ⟨by simpa [Except.toOption] using hb, trivial⟩⟩
  simp only [if_neg aw]
  generalize hn : c.log.length - c.seen.getD (c.place j) 0 = n
  have low := ct.low
  generalize hz : (if (List.range' _ n).flatMap (c.frame · j) = [] then _ else _ : Except Abort Bytes) = last
  have fuel : n ≤ ((List.range' (c.seen.getD (c.place j) 0) n).flatMap (c.frame · j)).length := by
    rw [List.length_flatMap]
    refine (List.length_range' (s := c.seen.getD (c.place j) 0) (n := n) (step := 1)).ge.trans ?_
    rw [← List.length_map (f := fun k => (c.frame k j).length)]
    refine List.length_le_sum_of_one_le _ fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    rw [frame_eq (by have := List.mem_range'_1.1 hk; omega), length_framed]; omega
  obtain ⟨a1, a2, a3, a4, a5⟩ := frames_walk hF hf (w.O.hedge (xs j).hedge (((xs j).calls + 1) % 2 ^ 64)) (xs j) t3 t4 n _ (by omega) _
    { xs j with stored := none, calls := ((xs j).calls + 1) % 2 ^ 64 } last fuel low t2 t1 (.stay rfl rfl) nofun
  generalize Member.frames _ _ _ _ _ _ _ _ _ = r at a1 a2 a3 a4 a5
  obtain ⟨o, z⟩ := r
  dsimp only at a1 a2 a3 a4 a5
  have fin (o' : Except Abort Bytes) (ho : ∀ b, o' = .ok b → Verified w.O w.x w.me j b → ¬ Waits c → (b = 13 :: word z.seen ∧ z.seen < c.log.length ∧
      (msg c z.seen j).head? ∈ [some 5, some 6, some 9, some 7, some 10] ∧ ∃ u coins err, bare u = bare z ∧
        w.take j coins u (msg c z.seen j) = .error err ∧ (err = .tooFew ∨ err = .notApproved)) ∨ z.seen = c.log.length ∧
      ((∃ u, w.Walk c j (xs j) u ∧ w.Hop c j u b true z) ∨ w.Certifies c M j b) ∧ (¬ Waits c → w.Good c M j b)) :
      w.Walk c j (xs j) z ∧ w.Trail c M A j z ∧ (c.away.getD (c.place j) false = true → z.seen = (xs j).seen) ∧
      ∀ b ∈ o'.toOption.toList ++ (z.stored.map (·.2)).toList, Verified w.O w.x w.me j b → ¬ Waits c → _ :=
    ⟨a3, ⟨S, a2, a1, t3, t4, t5, t6⟩, fun e => absurd e aw, fun b hb v nw => by
      rcases List.mem_append.1 hb with hb | hb
      · exact ho b (by cases o' <;> simp_all [Except.toOption]) v nw
      · obtain ⟨s, hs, rfl⟩ : ∃ s ∈ z.stored, s.2 = b := by simpa using hb
        obtain ⟨-, b2, b3⟩ := a4 s hs v
        refine .inr ⟨b2, .inr b3, fun _ => ?_⟩
        obtain ⟨m, rho, t, s1, rfl, q⟩ := id b3
        exact ⟨by rw [q.1]; simp, by rw [m]; exact .inr b3⟩⟩
  have lack {err} (e : o = .error err) (he : err = .tooFew ∨ err = .notApproved) := fin (.ok (13 :: word z.seen)) fun b hb _ _ => by
    cases hb
    rcases a5 with ⟨-, q⟩ | ⟨err', q, q'⟩ | ⟨_, q, -⟩
    · rw [e] at q; subst hz; split at q
      · cases q
      · cases q; simp at he
    · obtain rfl : err' = err := Except.error.inj (q.symm.trans e)
      exact .inl ⟨rfl, (q' he).1, handle_lack (msg_ne hF (q' he).1 j) (q' he).2 he, z, _, _, rfl, (q' he).2, he⟩
    · rw [e] at q; cases q
  split
  · rename_i q; cases q; exact lack rfl (.inl rfl)
  · rename_i q; cases q; exact lack rfl (.inr rfl)
  refine fin o fun b e v nw => ?_
  rcases a5 with ⟨l, q⟩ | ⟨_, q, -⟩ | ⟨b', q, l, u, g⟩
  · have : c.seen.getD (c.place j) 0 < c.log.length := by
      by_cases sd : c.side = .none
      · exact ct.news nw sd (Bool.eq_false_iff.2 aw)
      · have := (ct.lacks sd (sv.resolve_left (by revert sd; cases c.side <;> simp))).2.1; omega
    rw [if_neg fun h => by rw [h, List.length_nil] at fuel; omega] at hz
    exact nomatch (e.symm.trans q).trans hz.symm
  · rw [e] at q; cases q
  · obtain rfl : b' = b := Except.ok.inj (q.symm.trans e)
    exact .inr ⟨l, .inl u, g v⟩
/-- A request to attest leaves the member as it is, and a reply is a signature on the noted statement. -/
theorem attests (h : w.Inv c xs M A) (hs : c.side = .attest) {d} (hd : (i, d) ∈ c.outgoing) (y : Member) :
    bare (w.respond i y d).2 = bare y ∧ (w.respond i y d).2.seen = y.seen ∧ ∃ s, (i, s) ∈ c.vouched.2.1 ∧
      ∀ b ∈ (w.respond i y d).1, ∃ coins, b = 14 :: { w.me i with fresh := coins }.sign w.O "gyre/statement" s := by
  unfold Lead.outgoing at hd
  rw [if_pos (by rw [hs])] at hd
  obtain ⟨⟨j, s⟩, hj, e⟩ := List.mem_map.1 hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have l := h.shape.statements _ hj
  dsimp only at l
  have e : ([255, 255, 255, 255, 65, 0, 0, 0, 13] ++ s : Bytes) = framed (2 ^ 32 - 1) (13 :: s) := by
    rw [framed, List.length_cons, l, show word (2 ^ 32 - 1) = [255, 255, 255, 255] by decide, show word (64 + 1) = [65, 0, 0, 0] by decide]; rfl
  rw [e]
  unfold World.respond Party.respond Member.step
  dsimp only [Option.map_some]
  rw [length_framed, Nat.add_comm 8, frames_attest ((13 :: s).length + 7) _ (m := 13 :: s) rfl nofun (by simp [l])]
  generalize ha : Member.attest _ _ _ _ = o
  have k : o = .error .malformed ∨ o = .error .outOfTurn ∨ ∃ coins, o = .ok (14 :: { w.me j with fresh := coins }.sign w.O "gyre/statement" s) := by
    subst ha
    unfold Member.attest
    simp only [bind, Except.bind]
    split_ifs
    exacts [.inl rfl, .inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]
  rcases k with rfl | rfl | ⟨coins, rfl⟩
  exacts [⟨rfl, rfl, s, hj, fun b hb => by simp [Except.toOption] at hb⟩, ⟨rfl, rfl, s, hj, fun b hb => by simp [Except.toOption] at hb⟩,
    ⟨rfl, rfl, s, hj, fun b hb => ⟨coins, by simpa [Except.toOption] using hb⟩⟩]
end Gyre.Party.Naming
