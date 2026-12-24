import Gyre.Party.Many.Proof.SeedShape
/-! # The places that honest moves have read -/
noncomputable section
namespace Gyre.Party.Many.Seeds
open Common Classical Finset Member Gyre.Party.Seeds
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open scoped ENNReal
variable {p : Setup} {κ : Fixed} {K : ℕ} {g : Table} {wide : Bool} {ids : Fin p.N → Seed} {links : Fin K → Seed} {a : ℕ} (k : Early p a)

/-- The place lies in the cell of keys of the process `x`. -/
def Cell (x : Pr p) (b : Bytes) : Prop := ∃ i, b = List.ofFn x.member.2.seed ++ (x.member.1.batch.sid ++ word x.member.1.me) ++ word i
/-- What holds of a place that an honest move before move `m` has read. Link keys and the coins of links are read at the start. -/
def Mark (st : Drawn.State p) (gh : Ghost) (m : ℕ) : Pt → Prop
  | (.kem, _, _) | (.link, _, _) => True
  | (.sign, b, _) => ∃ j : Fin a, j < m ∧ ((b.1.drop 96).take 64 = List.ofFn (hdg (k j).2) ∨ (b.1.drop 96).take 64 = List.ofFn (k j).1)
  | (.hedge, b, _) => ∃ j : Fin a, j < m ∧ ∃ c < 2 ^ 64, b.1 = List.ofFn (hsd (k j).2) ++ word c ++ word (c / 2 ^ 32) ∧
      ∀ (n : ℕ) x, st.procs[n]? = some x → (gh.getD n ([], [])).2 = List.ofFn (hsd (k j).2) → c ≤ x.member.1.calls
  | (.session, b, _) => ∃ j : Fin a, j < m ∧ b.1.take 64 = bs (k j).2 ∧
      ∀ (n : ℕ) x, st.procs[n]? = some x → (gh.getD n ([], [])).1 = bs (k j).2 → ¬ Waits x.member.1
  | (.key, b, h) | (.coin, b, h) => h = false ∧ ∃ (n : ℕ) (x : Pr p), st.procs[n]? = some x ∧ ¬ Waits x.member.1 ∧ Cell x b.1
  | (_, b, _) => ∃ j : Fin a, j < m ∧ (b.1.drop 64).take 64 = List.ofFn (k j).1
/-- What holds of the processes. -/
structure Sound (st : Drawn.State p) (gh : Ghost) (m : ℕ) : Prop where
  len : gh.length = st.procs.length
  procs : ∀ (n : ℕ) x, st.procs[n]? = some x → Fine x ∧ x.member.1.calls ≤ m ∧ ∃ j : Fin a, j < m ∧ gh.getD n ([], []) = (bs (k j).2, List.ofFn (hsd (k j).2))
  apart : ∀ n n', n < gh.length → n' < gh.length → (gh.getD n ([], [])).1 = (gh.getD n' ([], [])).1 ∨ (gh.getD n ([], [])).2 = (gh.getD n' ([], [])).2 → n = n'
variable {k}
theorem Sound.fine {st gh m} (S : Sound k st gh m) : ∀ y ∈ st.procs, Fine y := fun y h => let ⟨n, h⟩ := List.getElem?_of_mem h; (S.procs n y h).1
theorem sign_part {j h y} (hl : h.length = 64) : ((inp (ck κ g ids j ++ h ++ List.ofFn (y : Seed))).1.drop 96).take 64 = h := by
  rw [inp_val (by simp [ck_len, hl]), List.append_assoc, List.drop_left' (ck_len ..), List.take_left' hl]
theorem join_part {i t} {v : Seed} (ht : t.length = 64) : (inp (lk links i ++ List.ofFn v ++ t)).1.take 64 = lk links i ∧
    ((inp (lk links i ++ List.ofFn v ++ t)).1.drop 64).take 64 = List.ofFn v := by
  rw [inp_val (by simp only [List.length_append, lk_len, ht, List.length_ofFn]; norm_num), List.append_assoc, List.take_left' (lk_len ..),
    List.drop_left' (lk_len ..), List.take_left' List.length_ofFn]; exact ⟨rfl, rfl⟩
/-- The kinds of places of a move. -/
inductive Kind (x : Move p) (st : Drawn.State p) (gh : Ghost) (v : Seed) (e : Draw p) : Slot p.N → Pt → Prop
  | sign {j h y} : (h = List.ofFn v ∨ h = List.ofFn (hdg e)) → (∀ y' q, q ∈ place κ K g wide ids links x st gh v e (.sign y') →
      q = (.sign, inp (ck κ g ids j ++ h ++ List.ofFn y'), false)) → Kind x st gh v e (.sign y) (.sign, inp (ck κ g ids j ++ h ++ List.ofFn y), false)
  | join {j c job i t l tag u} : x = .join j c job → i < K → t.length = 64 →
      (l = .spare u ∧ tag = .spare ∨ l = .nonce u ∧ tag = .nonce ∨ l = .batch u ∧ tag = .batch ∨ l = .hedgeSeed u ∧ tag = .hedgeSeed) →
      Kind x st gh v e l (tag, inp (lk links i ++ List.ofFn v ++ t), u)
  | first {j c job u} : x = .join j c job → Kind x st gh v e (.hedge u) (.hedge, inp (List.ofFn (hsd e) ++ word 0 ++ word 0), u)
  | hedge {n b y u} : x = .deliver n b → ¬ Shut st b → st.procs[n]? = some y → Kind x st gh v e (.hedge u) (.hedge, inp ((gh.getD n ([], [])).2 ++
      word ((y.member.1.calls + 1) % 2 ^ 64) ++ word ((y.member.1.calls + 1) % 2 ^ 64 / 2 ^ 32)), u)
  | session {n b y B} : x = .deliver n b → ¬ Shut st b → st.procs[n]? = some y → opens (base κ g) y.member.1 b = some B →
      Kind x st gh v e .session (.session, inp ((gh.getD n ([], [])).1 ++ (B.sid ++ word y.member.1.me)), false)
  | key {n b y B l i j tag} : x = .deliver n b → ¬ Shut st b → st.procs[n]? = some y → opens (base κ g) y.member.1 b = some B →
      numberOf κ ids y.record l = some i → (j = .key l ∧ tag = .key ∨ j = .coin l ∧ tag = .coin) →
      Kind x st gh v e j (tag, inp (List.ofFn (e .session) ++ (B.sid ++ word y.member.1.me) ++ word i), false)
theorem kind_of {x st gh v e j q} (h : q ∈ place κ K g wide ids links x st gh v e j) : Kind (κ := κ) (g := g) (wide := wide) (ids := ids) (links := links) x st gh v e j q := by
  cases x with
  | hash | approve | erase => cases h
  | link | endorse | receive =>
    cases j <;> cases h
    exact .sign (.inl rfl) fun y' q h => (Option.some.inj h).symm
  | join _ c job =>
    simp only [place] at h; obtain ⟨i, hc, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> [skip; cases h]
    rename_i hi
    cases j <;> cases h
    · exact .join rfl hi (digest_len κ g ..) (.inl ⟨rfl, rfl⟩)
    · exact .join rfl hi (digest_len κ g ..) (.inr (.inl ⟨rfl, rfl⟩))
    · exact .sign (.inr rfl) fun y' q h => by simp only [place, hc, Option.bind_some, if_pos hi] at h; exact (Option.some.inj h).symm
    · exact .join rfl hi (digest_len κ g ..) (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact .join rfl hi (digest_len κ g ..) (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    · exact .first rfl
  | deliver n b =>
    simp only [place] at h; split at h; cases h
    rename_i hb; obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    cases j <;> try cases h
    · obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h; exact .key rfl hb hy hB hi (.inl ⟨rfl, rfl⟩)
    · obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h; exact .key rfl hb hy hB hi (.inr ⟨rfl, rfl⟩)
    · exact .sign (.inr rfl) fun y' q h => by simp only [place, if_neg hb, hy, Option.bind_some] at h; exact (Option.some.inj h).symm
    · exact .hedge rfl hb hy
    · obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 h; exact .session rfl hb hy hB
theorem Kind.tag {x st gh v e j q} (h : Kind (κ := κ) (g := g) (wide := wide) (ids := ids) (links := links) x st gh v e j q) : (q.1, q.2.2) = slotTag j := by
  cases h with
  | join _ _ _ o => rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  | key _ _ _ _ _ o => rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  | _ => rfl
theorem Kind.cell {x st gh v e j q l} (h : Kind (κ := κ) (g := g) (wide := wide) (ids := ids) (links := links) x st gh v e j q)
    (hj : j = .key l ∨ j = .coin l) : ∃ n b y B i, x = .deliver n b ∧ st.procs[n]? = some y ∧ opens (base κ g) y.member.1 b = some B ∧
      numberOf κ ids y.record l = some i ∧ q.2.1 = inp (List.ofFn (e .session) ++ (B.sid ++ word y.member.1.me) ++ word i) := by
  cases h with
  | key a _ b c d o => refine ⟨_, _, _, _, _, a, b, c, ?_, rfl⟩; rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hj with e | e <;> cases e <;> exact d
  | join _ _ _ o => rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hj with e | e <;> cases e
  | _ => rcases hj with e | e <;> cases e
theorem Kind.signed {x st gh v e j q y} (h : Kind (κ := κ) (g := g) (wide := wide) (ids := ids) (links := links) x st gh v e j q)
    (hj : j = .sign y) : ∃ i u, u.length = 64 ∧ ∀ y' q, q ∈ place κ K g wide ids links x st gh v e (.sign y') →
      q = (.sign, inp (ck κ g ids i ++ u ++ List.ofFn y'), false) := by
  cases h with
  | sign o b => exact ⟨_, _, by rcases o with rfl | rfl <;> exact List.length_ofFn, b⟩
  | join _ _ _ o => rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
  | key _ _ _ _ _ o => rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
  | _ => cases hj
theorem Kind.unlinked {x st gh v e j q i l} (h : Kind (κ := κ) (g := g) (wide := wide) (ids := ids) (links := links) x st gh v e j q) : j ≠ .link i l := fun hj => by
  cases h with
  | join _ _ _ o => rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
  | key _ _ _ _ _ o => rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
  | _ => cases hj
/-- The places of one move are distinct. -/
theorem place_inj {x} {st : Drawn.State p} {gh v e} (F : ∀ y ∈ st.procs, Fine y) (j j') :
    ∀ y ∈ place κ K g wide ids links x st gh v e j, y ∈ place κ K g wide ids links x st gh v e j' → j = j' := fun y h h' => by
  have A := kind_of h; have B := kind_of h'
  have T := A.tag.symm.trans B.tag
  have cell {l l'} (o : j = .key l ∨ j = .coin l) (o' : j' = .key l' ∨ j' = .coin l') : l = l' := by
    obtain ⟨n, b, z, D, i, e1, h1, h2, n1, q1⟩ := A.cell o; obtain ⟨_, _, _, _, i', e2, h3, h4, n2, q2⟩ := B.cell o'
    cases e1.symm.trans e2; cases h1.symm.trans h3; cases h2.symm.trans h4
    have ln := (opens_some (digest_len κ g) h2).2
    have f := (F z (List.mem_of_getElem? h1)).small
    have a1 := all_le f (party_mem (numberOf_some n1)); have a2 := all_le f (party_mem (numberOf_some n2))
    obtain rfl := word_inj (a := i) (b := i') (by omega) (by omega) (List.append_cancel_left (inp_inj
      (by simp only [List.length_append, ln, word_len, List.length_ofFn]; norm_num)
      (by simp only [List.length_append, ln, word_len, List.length_ofFn]; norm_num) (q1.symm.trans q2)))
    exact Option.some.inj ((numberOf_some n1).symm.trans (numberOf_some n2))
  cases j <;> cases j' <;> simp only [slotTag, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at T <;> try rw [T]
  · exact absurd rfl A.unlinked
  · rw [cell (.inl rfl) (.inl rfl)]
  · rw [cell (.inr rfl) (.inr rfl)]
  · obtain ⟨i, u, ul, all⟩ := A.signed rfl
    have := inp_inj (by simp only [List.length_append, ck_len, ul, List.length_ofFn]; norm_num)
      (by simp only [List.length_append, ck_len, ul, List.length_ofFn]; norm_num) (Prod.mk.inj (Prod.mk.inj ((all _ _ h).symm.trans (all _ _ h'))).2).1
    rw [List.ofFn_injective (List.append_cancel_left this)]
  all_goals rfl
end Gyre.Party.Many.Seeds
