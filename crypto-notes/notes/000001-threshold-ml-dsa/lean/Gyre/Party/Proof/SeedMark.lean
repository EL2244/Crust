import Gyre.Party.Proof.SeedShape
/-! # Couple: the places that honest moves have read -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Finset Member
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
variable {p : Setup} (κ : Fixed) (g : Table) (wide : Bool) (ids links : Fin p.N → Seed) {a : ℕ} (k : Early p a)

def bs (d : Draw p) : Bytes := List.ofFn (glue (d (.batch false)) (d (.batch true)))
/-- The place lies in the cell of keys of the process `x`. -/
def Cell (x : Drawn.Proc p) (b : Bytes) : Prop := ∃ l : Fin p.N, b = List.ofFn x.wallet.seed ++ (x.member.batch.sid ++ word x.party) ++ word (l.val + 1)
/-- What holds of a place that an honest move before move `m` has read. -/
def Mark (st : Drawn.State p) (gh : Ghost) (m : ℕ) : Pt → Prop
  | (.kem, b, _) => ∃ i, b.1.take 64 = List.ofFn (links i)
  | (.link, b, _) => (∃ i, b.1.take 64 = List.ofFn (links i)) ∧ st.record ≠ none
  | (.sign, b, _) => (∃ i, b.1.take 32 = List.ofFn (hi (ids i))) ∧ ∃ j : Fin a, j < m ∧
      ((b.1.drop 96).take 64 = List.ofFn (hdg (k j).2) ∨ (b.1.drop 96).take 64 = List.ofFn (k j).1)
  | (.hedge, b, _) => ∃ j : Fin a, j < m ∧ ∃ c < 2 ^ 64, b.1 = List.ofFn (hsd (k j).2) ++ word c ++ word (c / 2 ^ 32) ∧
      ∀ (n : ℕ) x, st.procs[n]? = some x → (gh.getD n ([], [])).2 = List.ofFn (hsd (k j).2) → c ≤ x.member.calls
  | (.session, b, _) => ∃ j : Fin a, j < m ∧ b.1.take 64 = bs (k j).2 ∧
      ∀ (n : ℕ) x, st.procs[n]? = some x → (gh.getD n ([], [])).1 = bs (k j).2 → ¬ Waits x.member
  | (.key, b, h) | (.coin, b, h) => h = false ∧ ∃ (n : ℕ) (x : Drawn.Proc p), st.procs[n]? = some x ∧ ¬ Waits x.member ∧ Cell x b.1
  | (_, b, _) => (∃ i, b.1.take 64 = List.ofFn (links i)) ∧ ∃ j : Fin a, j < m ∧ (b.1.drop 64).take 64 = List.ofFn (k j).1
/-- What holds of the processes. -/
structure Sound (st : Drawn.State p) (gh : Ghost) (m : ℕ) : Prop where
  len : gh.length = st.procs.length
  procs : ∀ (n : ℕ) x, st.procs[n]? = some x → Fit x.member ∧ Honest p x.party ∧ x.member.calls ≤ m ∧
    ∃ j : Fin a, j < m ∧ gh.getD n ([], []) = (bs (k j).2, List.ofFn (hsd (k j).2))
  apart : ∀ n n', n < gh.length → n' < gh.length → (gh.getD n ([], [])).1 = (gh.getD n' ([], [])).1 ∨ (gh.getD n ([], [])).2 = (gh.getD n' ([], [])).2 → n = n'
  disk : ∀ x ∈ st.disk, Honest p x.1
variable {κ g wide ids links k}
theorem inp_val {b : Bytes} (h : b.length < 2 ^ 64) : (inp b).1 = b := by unfold inp; rw [dif_pos h]
theorem bs_len (d : Draw p) : (bs d).length = 64 := List.length_ofFn
theorem word_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : word a = word b) : a = b := by rw [← number_word ha, h, number_word hb]
theorem words_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : word a ++ word (a / 2 ^ 32) = word b ++ word (b / 2 ^ 32)) : a = b := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [word_len])
  have e1 : a % 256 ^ 4 = b % 256 ^ 4 := (number_digits 4 a).symm.trans ((congrArg number h1).trans (number_digits 4 b))
  have := word_inj (by omega) (by omega) h2; omega
theorem ck_take {i} (h : Honest p i) : ∃ j, ∀ r, (ck κ g ids i ++ r).take 32 = List.ofFn (hi (ids j)) := by
  obtain ⟨j, -, rfl⟩ := h
  refine ⟨j, fun r => ?_⟩
  have : (identity p κ ids (j.val + 1) []).coins = List.ofFn (hi (ids j)) := by simp only [identity, drop_hi]; simp [Circuit.nth]
  rw [ck, this, List.append_assoc, List.take_left' (by simp)]
theorem lk_take {i} (h : Honest p i) : ∃ j, ∀ r, (lk links i ++ r).take 64 = List.ofFn (links j) := by
  obtain ⟨j, -, rfl⟩ := h; exact ⟨j, fun r => by rw [lk_val, List.take_left' (by simp)]⟩
theorem sign_parts {i h y} (hi : Honest p i) (hl : h.length = 64) : let b := (inp (ck κ g ids i ++ h ++ List.ofFn (y : Seed))).1
    (∃ j, b.take 32 = List.ofFn (Seeds.hi (ids j))) ∧ (b.drop 96).take 64 = h := by
  rw [inp_val (by simp [ck_len, hl]), List.append_assoc]
  exact ⟨(ck_take hi).imp fun _ h => h _, by rw [List.drop_left' (ck_len ..), List.take_left' hl]⟩
/-- The kinds of places of a move. -/
inductive Kind (x : Move) (st : Drawn.State p) (gh : Ghost) (v : Seed) (e : Draw p) : Slot p.N → Pt → Prop
  | sign {i h y} : Honest p i → (h = List.ofFn v ∨ h = List.ofFn (hdg e)) → (∀ y' q, q ∈ place κ g wide ids links x st gh v e (.sign y') →
      q = (.sign, inp (ck κ g ids i ++ h ++ List.ofFn y'), false)) → Kind x st gh v e (.sign y) (.sign, inp (ck κ g ids i ++ h ++ List.ofFn y), false)
  | link {c i l} : x = .record c → Records κ ids st c → (List.finRange p.N).find? (fun k => (base κ g).digest 9 (c.linkKey (l.val + 1)) =
      (base κ g).digest 9 (c.linkKey (k.val + 1))) = some l →
      Kind x st gh v e (.link i l) (.link, inp (lk links (i.val + 1) ++ (base κ g).digest 9 (c.linkKey (l.val + 1))), false)
  | join {i job t j tag u} : x = .join i job → Honest p i → t.length = 64 →
      (j = .spare u ∧ tag = .spare ∨ j = .nonce u ∧ tag = .nonce ∨ j = .batch u ∧ tag = .batch ∨ j = .hedgeSeed u ∧ tag = .hedgeSeed) →
      Kind x st gh v e j (tag, inp (lk links i ++ List.ofFn v ++ t), u)
  | first {i job u} : x = .join i job → Kind x st gh v e (.hedge u) (.hedge, inp (List.ofFn (hsd e) ++ word 0 ++ word 0), u)
  | hedge {n b y u} : x = .deliver n b → ¬ 2 ^ 62 ≤ b.length → st.procs[n]? = some y → Kind x st gh v e (.hedge u) (.hedge, inp ((gh.getD n ([], [])).2 ++
      word ((y.member.calls + 1) % 2 ^ 64) ++ word ((y.member.calls + 1) % 2 ^ 64 / 2 ^ 32)), u)
  | session {n b y B} : x = .deliver n b → ¬ 2 ^ 62 ≤ b.length → st.procs[n]? = some y → opens (base κ g) y.member b = some B →
      Kind x st gh v e .session (.session, inp ((gh.getD n ([], [])).1 ++ (B.sid ++ word y.party)), false)
  | key {n b y B l j tag} : x = .deliver n b → ¬ 2 ^ 62 ≤ b.length → st.procs[n]? = some y → opens (base κ g) y.member b = some B →
      (j = .key l ∧ tag = .key ∨ j = .coin l ∧ tag = .coin) →
      Kind x st gh v e j (tag, inp (List.ofFn (e .session) ++ (B.sid ++ word y.party) ++ word (l.val + 1)), false)
theorem kind_of {x st gh m v e j q} (S : Sound k st gh m) (h : q ∈ place κ g wide ids links x st gh v e j) :
    Kind (κ := κ) (g := g) (wide := wide) (ids := ids) (links := links) x st gh v e j q := by
  cases x with
  | hash | approve => cases h
  | link i pu =>
    cases j <;> try cases h
    simp only [place] at h; split at h <;> cases h
    exact .sign ‹_ ∧ _›.1 (.inl rfl) fun y' q h => by simp only [place, if_pos ‹_ ∧ _›] at h; exact (Option.some.inj h).symm
  | endorse i name =>
    cases j <;> try cases h
    simp only [place] at h; split at h <;> cases h
    rename_i c
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (Option.isSome_map.symm.trans c)
    have := List.find?_some hz; simp only [decide_eq_true_eq] at this
    exact .sign (this.1 ▸ S.disk z (List.mem_of_find?_eq_some hz)) (.inl rfl) fun y' q h => by
      simp only [place, if_pos c] at h; exact (Option.some.inj h).symm
  | record c =>
    cases j <;> try cases h
    simp only [place] at h; split at h <;> cases h
    exact .link rfl ‹_ ∧ _›.1 ‹_ ∧ _›.2
  | join i job =>
    simp only [place] at h; obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> [skip; cases h]
    rename_i hi
    cases j <;> cases h
    · exact .join rfl hi.1 (digest_len κ g ..) (.inl ⟨rfl, rfl⟩)
    · exact .join rfl hi.1 (digest_len κ g ..) (.inr (.inl ⟨rfl, rfl⟩))
    · exact .sign hi.1 (.inr rfl) fun y' q h => by simp only [place, hc, Option.bind_some, if_pos hi] at h; exact (Option.some.inj h).symm
    · exact .join rfl hi.1 (digest_len κ g ..) (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact .join rfl hi.1 (digest_len κ g ..) (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    · exact .first rfl
  | deliver n b =>
    simp only [place] at h; split at h; cases h
    rename_i hb; obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    cases j <;> try cases h
    · obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 h; exact .key rfl hb hy hB (.inl ⟨rfl, rfl⟩)
    · obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 h; exact .key rfl hb hy hB (.inr ⟨rfl, rfl⟩)
    · exact .sign (S.procs n y hy).2.1 (.inr rfl) fun y' q h => by
        simp only [place, if_neg hb, hy, Option.bind_some] at h; exact (Option.some.inj h).symm
    · exact .hedge rfl hb hy
    · obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 h; exact .session rfl hb hy hB
theorem opens_some {O x b B} (len : ∀ k b, (O.digest k b).length = 64) (h : opens O x b = some B) : Waits x ∧ B.sid.length = 64 := by
  unfold opens at h; split at h
  · obtain ⟨_, e⟩ := opening_batch h; exact ⟨⟨_, ‹_›⟩, batchOf_sid len e⟩
  · cases h
theorem inp_inj {b b' : Bytes} (h : b.length < 2 ^ 64) (h' : b'.length < 2 ^ 64) (e : inp b = inp b') : b = b' := by
  rw [← inp_val h, e, inp_val h']
def slotTag {n : ℕ} : Slot n → Tag × Bool
  | .link .. => (.link, false) | .spare u => (.spare, u) | .nonce u => (.nonce, u) | .key _ => (.key, false) | .coin _ => (.coin, false)
  | .sign _ => (.sign, false) | .batch u => (.batch, u) | .hedgeSeed u => (.hedgeSeed, u) | .hedge u => (.hedge, u) | .session => (.session, false)
theorem Kind.tag {x st gh v e j q} (h : Kind (κ := κ) (g := g) (wide := wide) (ids := ids) (links := links) x st gh v e j q) :
    (q.1, q.2.2) = slotTag j := by
  cases h with
  | join _ _ _ o => rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  | key _ _ _ _ o => rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  | _ => rfl
theorem Kind.cell {x st gh v e j q l} (h : Kind (κ := κ) (g := g) (wide := wide) (ids := ids) (links := links) x st gh v e j q)
    (hj : j = .key l ∨ j = .coin l) : ∃ n b y B, x = .deliver n b ∧ st.procs[n]? = some y ∧ opens (base κ g) y.member b = some B ∧
      q.2.1 = inp (List.ofFn (e .session) ++ (B.sid ++ word y.party) ++ word (l.val + 1)) := by
  cases h with
  | key a _ b c o => refine ⟨_, _, _, _, a, b, c, ?_⟩; rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hj with e | e <;> cases e <;> rfl
  | join _ _ _ o => rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hj with e | e <;> cases e
  | _ => rcases hj with e | e <;> cases e
theorem Kind.linked {x st gh v e j q i l} (h : Kind (κ := κ) (g := g) (wide := wide) (ids := ids) (links := links) x st gh v e j q)
    (hj : j = .link i l) : ∃ c, x = .record c ∧ (List.finRange p.N).find? (fun k => (base κ g).digest 9 (c.linkKey (l.val + 1)) =
      (base κ g).digest 9 (c.linkKey (k.val + 1))) = some l ∧ q.2.1 = inp (lk links (i.val + 1) ++ (base κ g).digest 9 (c.linkKey (l.val + 1))) := by
  cases h with
  | link a _ b => cases hj; exact ⟨_, a, b, rfl⟩
  | join _ _ _ o => rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
  | key _ _ _ _ o => rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
  | _ => cases hj
theorem Kind.signed {x st gh v e j q y} (h : Kind (κ := κ) (g := g) (wide := wide) (ids := ids) (links := links) x st gh v e j q)
    (hj : j = .sign y) : ∃ i u, u.length = 64 ∧ ∀ y' q, q ∈ place κ g wide ids links x st gh v e (.sign y') →
      q = (.sign, inp (ck κ g ids i ++ u ++ List.ofFn y'), false) := by
  cases h with
  | sign _ o b => exact ⟨_, _, by rcases o with rfl | rfl <;> exact List.length_ofFn, b⟩
  | join _ _ _ o => rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
  | key _ _ _ _ o => rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
  | _ => cases hj
/-- The places of one move are distinct. -/
theorem place_inj {x st gh m v e} (S : Sound k st gh m) (hN : p.N ≤ 128) (inj : Function.Injective links) (j j') :
    ∀ y ∈ place κ g wide ids links x st gh v e j, y ∈ place κ g wide ids links x st gh v e j' → j = j' := fun y h h' => by
  have A := kind_of S h; have B := kind_of S h'
  have T := A.tag.symm.trans B.tag
  have cell {l l'} (o : j = .key l ∨ j = .coin l) (o' : j' = .key l' ∨ j' = .coin l') : l = l' := by
    obtain ⟨n, b, z, D, e1, h1, h2, q1⟩ := A.cell o; obtain ⟨_, _, _, _, e2, h3, h4, q2⟩ := B.cell o'
    cases e1.symm.trans e2; cases h1.symm.trans h3; cases h2.symm.trans h4
    have ln := (opens_some (digest_len κ g) h2).2
    have := word_inj (by omega) (by omega) (List.append_cancel_left (inp_inj (by simp only [List.length_append, ln, word_len, List.length_ofFn]; norm_num)
      (by simp only [List.length_append, ln, word_len, List.length_ofFn]; norm_num) (q1.symm.trans q2)))
    exact Fin.ext (Nat.succ.inj this)
  cases j <;> cases j' <;> simp only [slotTag, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at T <;> try rw [T]
  · obtain ⟨c, e1, f, q1⟩ := A.linked rfl; obtain ⟨_, e2, f', q2⟩ := B.linked rfl; cases e1.symm.trans e2
    obtain ⟨a1, a2⟩ := List.append_inj (inp_inj (by rw [List.length_append, lk_len, digest_len]; norm_num)
      (by rw [List.length_append, lk_len, digest_len]; norm_num) (q1.symm.trans q2)) (by rw [lk_len, lk_len])
    rw [lk_val, lk_val] at a1; rw [a2, f'] at f
    rw [inj (List.ofFn_injective a1), Option.some.inj f]
  · rw [cell (.inl rfl) (.inl rfl)]
  · rw [cell (.inr rfl) (.inr rfl)]
  · obtain ⟨i, u, ul, all⟩ := A.signed rfl
    have := inp_inj (by simp only [List.length_append, ck_len, ul, List.length_ofFn]; norm_num)
      (by simp only [List.length_append, ck_len, ul, List.length_ofFn]; norm_num) (Prod.mk.inj (Prod.mk.inj ((all _ _ h).symm.trans (all _ _ h'))).2).1
    rw [List.ofFn_injective (List.append_cancel_left this)]
  all_goals rfl
end Gyre.Party.Seeds
