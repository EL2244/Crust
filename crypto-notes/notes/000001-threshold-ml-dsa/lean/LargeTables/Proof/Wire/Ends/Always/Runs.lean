import LargeTables.Proof.Wire.Ends.Always.Frame
import LargeTables.Proof.Wire.Ends.LocStep

/-! # The outcomes of the steps that draw -/
noncomputable section
namespace LargeTables.Wire.Ends.Always
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position KeyTest)
open MoulinCores (Chal)
open LargeTables.Signer.Using (baseOf tossed Valid Bound listed Lists)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C : Finset p.Party} {Q : ℕ} {key : Key} {W : Desk R}

theorem of_booked {x r} (e : r ∈ (booked g C Q W x).support) : ∃ u ∈ (lawWith (half g) (Book.step C Q x W.book) W.shifts).support,
    r = (u.1.1, { W with book := u.1.2, shifts := u.2 }) := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 e; exact ⟨u, hu, rfl⟩
theorem of_map {τ α β : Type} {h : (z : Bytes ⊕ Ask p) → τ → PMF (Two (fun _ => Out) Ask.Reply z × τ)} {z : Ask p} {f : z.Reply → α} {t u}
    (e : u ∈ (lawWith h (f <$> vault z) t).support) : ∃ r ∈ (h (.inr z) t).support, u = (f r.1, r.2) := by
  rw [lawWith_map, law_vault] at e
  obtain ⟨r, a, b⟩ := (PMF.mem_support_map_iff ..).1 e
  exact ⟨r, a, b.symm⟩

theorem booked_plus {κ l i r} (e : r ∈ (booked g C Q W (.plus κ l i)).support) : ∃ T, Grown W.shifts T ∧ r.2 = { W with shifts := T } := by
  obtain ⟨u, hu, rfl⟩ := of_booked e
  unfold Book.step at hu
  split at hu
  · obtain ⟨y, hy, rfl⟩ := of_map (β := Unit) hu
    exact ⟨_, (lookUp_grown hy).1, rfl⟩
  · rw [mem_lawWith_pure.1 hu]; exact ⟨_, .refl _, rfl⟩

theorem booked_list {j l r} (e : r ∈ (booked g C Q W (.list j l)).support) : (r.1 = none ∧ r.2 = W) ∨
    (r.1 ≠ none ∧ Lists W.book j l ∧ ∃ ρ S, r.2 = { W with book := { listed W.book j l with records := ρ, signed := S } }) := by
  obtain ⟨u, hu, rfl⟩ := of_booked e
  unfold Book.step at hu
  split at hu
  swap
  · rw [mem_lawWith_pure.1 hu]; exact .inl ⟨rfl, rfl⟩
  simp only [act] at hu
  split_ifs at hu with a b
  · obtain ⟨y, hy, rfl⟩ := of_map (β := Unit) hu
    rw [(PMF.mem_support_pure_iff ..).1 hy]
    exact .inr ⟨nofun, ⟨⟨a.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩, a.2.1, a.2.2.2.2.2.1⟩, _, _, rfl⟩
  · rw [mem_lawWith_pure.1 hu]
    exact .inr ⟨nofun, ⟨⟨a.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩, a.2.1, a.2.2.2.2.2.1⟩, _, _, rfl⟩
  · rw [mem_lawWith_pure.1 hu]; exact .inl ⟨rfl, rfl⟩

theorem numbers_still (xs : List (Position × Chal)) (T : Shifts p) {u}
    (e : u ∈ (lawWith (half g) (xs.mapM (β := Long) fun x => vault (.number x.1.attempt x.1.kit x.2)) T).support) : u.2 = T := by
  induction xs generalizing u with
  | nil => rw [mem_lawWith_pure.1 e]
  | cons x xs ih =>
    rw [List.mapM_cons] at e
    obtain ⟨s, hs, e⟩ := mem_lawWith_seq.1 e
    rw [law_vault] at hs
    rw [(PMF.mem_support_pure_iff ..).1 hs] at e
    obtain ⟨t, ht, e⟩ := mem_lawWith_seq.1 e
    rw [mem_lawWith_pure.1 e]; exact ih (u := t) ht
theorem booked_number (hk : ∀ k ∈ W.book.key, k = key.pub) {j n toss r} (e : r ∈ (booked g C Q W (.number j n toss)).support) : ∃ T, Grown W.shifts T ∧
    ((r.1 = none ∧ (r.2 = { W with shifts := T } ∨ r.2 = { W with book := W.book.leave j n fun _ => False, shifts := T })) ∨
    ∃ o chals D ρ, W.book.lists j n = some o ∧ o.view.toss = none ∧ Picked g key T o.view.list toss chals ∧ r.1 = some (⟨tossed o.view.list toss, chals⟩, D) ∧
      r.2 = { W with book := { W.book.send j n ⟨tossed o.view.list toss, chals⟩ with records := ρ }, shifts := T }) := by
  obtain ⟨u, hu, rfl⟩ := of_booked e
  have none' (h : u = ((none, W.book), W.shifts)) : ∃ T, Grown W.shifts T ∧ u.1.1 = none ∧ ({ W with book := u.1.2, shifts := u.2 } : Desk R) = { W with shifts := T } :=
    ⟨_, .refl _, by rw [h], by rw [h]⟩
  unfold Book.step at hu
  split at hu
  swap
  · obtain ⟨T, a, b, c⟩ := none' (mem_lawWith_pure.1 hu); exact ⟨T, a, .inl ⟨b, .inl c⟩⟩
  next k hk' =>
  obtain rfl := hk k hk'
  simp only [act] at hu
  cases ho : W.book.lists j n with
  | none => rw [ho] at hu; obtain ⟨T, a, b, c⟩ := none' (mem_lawWith_pure.1 hu); exact ⟨T, a, .inl ⟨b, .inl c⟩⟩
  | some o =>
    rw [ho, Option.elim_some] at hu
    split_ifs at hu with z
    swap
    · obtain ⟨T, a, b, c⟩ := none' (mem_lawWith_pure.1 hu); exact ⟨T, a, .inl ⟨b, .inl c⟩⟩
    obtain ⟨s, hs, hu⟩ := mem_lawWith_seq.1 hu
    rw [law_picks (h := half g) (fun _ _ => rfl) id (fun _ T => T) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ _ => (PMF.map_id _).symm), PMF.mem_support_map_iff] at hs
    obtain ⟨s, hs, rfl⟩ := hs
    refine ⟨s.2, (picking_run _ hs).1, ?_⟩
    dsimp only at hu
    by_cases hn : none ∈ s.1
    · rw [if_pos hn] at hu; rw [mem_lawWith_pure.1 hu]; exact .inl ⟨rfl, .inr rfl⟩
    rw [if_neg hn] at hu
    refine .inr ⟨o, s.1.filterMap id, ?_⟩
    have pk := picked_of hs hn
    cases hr : (W.book.send j n ⟨{ list := o.view.list, toss := some toss }, s.1.filterMap id⟩).records n with
    | none => rw [hr] at hu; rw [mem_lawWith_pure.1 hu]; exact ⟨_, _, rfl, z, pk, rfl, rfl⟩
    | some rc =>
      rw [hr] at hu
      simp only [Option.elim] at hu
      split at hu
      · obtain ⟨d, hd, hu⟩ := mem_lawWith_seq.1 hu
        rw [mem_lawWith_pure.1 hu, numbers_still _ _ hd]; exact ⟨_, _, rfl, z, pk, rfl, rfl⟩
      · rw [mem_lawWith_pure.1 hu]; exact ⟨_, _, rfl, z, pk, rfl, rfl⟩

variable {s : State R}
theorem asks_key {r} (e : r ∈ (asks g C Q key s .key).support) : r.2 = s ∨ s.desk.book.key = none ∧
    r.2 = s.onBook { s.desk.book with key := if KeyTest key.2 then some key.pub else none, keyed := True } := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
  unfold Book.step at hu
  split at hu
  · rw [mem_lawWith_pure.1 hu]; exact .inl rfl
  next hk =>
  dsimp only at hu
  split_ifs at hu
  · rw [mem_lawWith_pure.1 hu]; exact .inl rfl
  · obtain ⟨y, hy, rfl⟩ := of_map (β := Unit) hu
    rw [(PMF.mem_support_pure_iff ..).1 hy]; exact .inr ⟨hk, rfl⟩
/-- The vault after the item y is drawn. -/
def Drew (y : Item) (V V' : Vault p) : Prop := (∀ a, y ≠ .attempt a → V'.nonces a = V.nonces a ∧ V'.masks a = V.masks a) ∧
  (∀ κ, y ≠ .kit κ → V'.kits κ = V.kits κ) ∧ ∀ n, y ≠ .coin n → V'.coins n = V.coins n
theorem asks_make {y r} (e : r ∈ (asks g C Q key s (making y)).support) : r.2 = s ∨ y ∉ s.desk.book.made ∧ ∃ V, Drew y s.vault V ∧
    r.2 = { s.onBook { s.desk.book with made := insert y s.desk.book.made } with vault := V } := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
  unfold Book.step at hu
  split at hu
  swap
  · cases y <;> (rw [mem_lawWith_pure.1 hu]; exact .inl rfl)
  cases y <;> simp only [making, act] at hu <;> split_ifs at hu with z <;> try (rw [mem_lawWith_pure.1 hu]; exact .inl rfl)
  all_goals obtain ⟨y, hy, rfl⟩ := of_map (β := Unit) hu; refine .inr ⟨z, y.2, ?_, rfl⟩
  · obtain ⟨x, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨μ, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    rw [(PMF.mem_support_pure_iff ..).1 hy]
    exact ⟨fun a ne => ⟨update_of_ne (by rintro rfl; exact ne rfl) .., update_of_ne (by rintro rfl; exact ne rfl) ..⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨x, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    rw [(PMF.mem_support_pure_iff ..).1 hy]
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun a ne => update_of_ne (by rintro rfl; exact ne rfl) .., fun _ _ => rfl⟩
  · obtain ⟨x, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    rw [(PMF.mem_support_pure_iff ..).1 hy]
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun a ne => update_of_ne (by rintro rfl; exact ne rfl) ..⟩

end LargeTables.Wire.Ends.Always
