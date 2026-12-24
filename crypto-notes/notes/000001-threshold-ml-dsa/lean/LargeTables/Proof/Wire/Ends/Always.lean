import LargeTables.Proof.Wire.Ends.Always.Posts
import LargeTables.Proof.Wire.Ends.Wp

/-! # Each move keeps the invariant, and each of its posts is allowed -/
noncomputable section
namespace LargeTables.Wire.Ends
namespace Always
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Shares)
open MoulinCores (Chal)
open LargeTables.Signer.Using (baseOf tossed)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {s : State R} {B : Rec R}

theorem home_spec (v : View p) {i : ℕ} (h : i < v.sent) : Released (home v i) i ∧ (home v i).counts ≠ [] ∧ (home v i).counts <+: v.counts := by
  set L := v.counts with hL
  have mono {a b : ℕ} (e : a ≤ b) : (L.take a).sum ≤ (L.take b).sum := (List.take_prefix_take_left e).sublist.sum_le_sum fun _ _ => Nat.zero_le _
  have ex : ∃ k, i < (L.take (k + 1)).sum := ⟨L.length, by rw [List.take_of_length_le (by omega)]; exact h⟩
  have lt : Nat.find ex < L.length := by
    by_contra u
    rcases Nat.eq_zero_or_pos L.length with z | z
    · rw [View.sent, ← hL, List.length_eq_zero_iff.1 z] at h; cases h
    · exact Nat.find_min ex (show L.length - 1 < _ by omega) (by rw [List.take_of_length_le (by omega)]; exact h)
  have e : {k ∈ range L.length | (L.take (k + 1)).sum ≤ i} = range (Nat.find ex) := by
    ext k
    rw [mem_filter, mem_range, mem_range]
    refine ⟨fun a => lt_of_not_ge fun b => (Nat.find_spec ex).not_ge ((mono (by omega)).trans a.2), fun a => ⟨by omega, not_lt.1 (Nat.find_min ex a)⟩⟩
  have c : (home v i).counts = L.take (Nat.find ex + 1) := by simp only [home, ← hL, e, card_range]
  refine ⟨⟨?_, by rw [View.sent, c]; exact Nat.find_spec ex⟩, by rw [c]; simp [List.ne_nil_of_length_pos (Nat.zero_lt_of_lt lt)], c ▸ List.take_prefix ..⟩
  rw [c, List.dropLast_eq_take, List.take_take, List.length_take, min_eq_left (show Nat.find ex + 1 ≤ _ from lt), Nat.add_sub_cancel, min_eq_left (Nat.le_succ _)]
  rcases Nat.eq_zero_or_pos (Nat.find ex) with z | z
  · simp [z]
  · have := Nat.find_min ex (show Nat.find ex - 1 < _ by omega)
    rwa [Nat.sub_add_cancel z, not_lt] at this
/-- Each earlier request of step 3 stands among the views of the party. -/
theorem prefix_called {D B₀} (h : Loc C D B₀) {j : p.Party} : ∀ (n : ℕ) {v : View p}, v ∈ B₀.called j → v.counts.length = n → ∀ L ≠ [], L <+: v.counts →
    { v with counts := L } ∈ B₀.called j
  | 0, v, _, e, L, a, b => (a (List.prefix_nil.1 (List.length_eq_zero_iff.1 e ▸ b))).elim
  | n + 1, v, hv, e, L, a, b => by
    by_cases z : L = v.counts
    · rw [z]; exact hv
    have l₁ := List.length_pos_iff.2 a
    have l₂ : L.length < v.counts.length := lt_of_le_of_ne b.length_le fun u => z (b.eq_of_length u)
    have w := ((h.form j v hv).2.2 (List.ne_nil_of_length_pos (by omega))).2.2.2.2
    rw [before, if_neg (by omega)] at w
    refine prefix_called h n w (by simp [e]) L a ?_
    rw [List.dropLast_eq_take]
    exact List.prefix_take_iff.2 ⟨b, by omega⟩

variable (h : Inv g C C' key s B)
include h
theorem show_ok {j n i v} (e : s.desk.shown j n i = some v) (k) : B.Allows C (.show j v (.ofNat 16 i) k) := by
  obtain ⟨o, ho, e⟩ := Option.bind_eq_some_iff.1 e
  split_ifs at e with lt
  cases e
  obtain ⟨a, b, c⟩ := home_spec o.view lt
  have oc := (h.1.loc.opened j n o ho).1
  have le := ((h.1.loc.form j _ oc).2.2 fun z => by rw [View.sent, z] at lt; cases lt).2.2.1
  have most := (h.1.loc.called j _ oc).2.2.1.2.2.1
  have : p.most ≤ 16 := by unfold Profile.most; split_ifs <;> omega
  have iv : (Fin.ofNat 16 i).val = i := Nat.mod_eq_of_lt (by omega)
  exact ⟨(h.2.releases j _).2 ⟨prefix_called h.1.loc _ oc rfl _ b c, b⟩, iv.symm ▸ a⟩

theorem number_ok {j n o toss chals T ρ} (ho : s.desk.book.lists j n = some o) (z : o.view.toss = none) (gr : Grown s.desk.shifts T)
    (pk : Picked g key T o.view.list toss chals) : let v := tossed o.view.list toss
    B.Allows C (.send j (.number v) (s.listJob key v.list) chals) ∧ Inv g C C' key
      (s.onDesk { s.desk with book := { s.desk.book.send j n ⟨v, chals⟩ with records := ρ }, shifts := T }) (B.sent C j (.number v) (s.listJob key v.list) chals) := by
  obtain ⟨oc, oi, ob, -⟩ := h.1.loc.opened j n o ho
  have lab : Under (.number (tossed o.view.list toss)) (tossed o.view.list toss) := .inr (.inl ⟨rfl, nofun, rfl⟩)
  have h' := inv_calm h (.refl h.1.loc) gr
  refine ⟨⟨(h.1.loc.called j _ oc).2.1, fun a => ?_, job_same h'.2 lab ⟨nofun, fun t e => by cases e; exact pk⟩, nofun, rfl, ?_, (base_eq h oc :), pk.1⟩,
    later_ok h ho (h.1.loc.number_later ho z toss chals) gr pk (.inl rfl) lab rfl rfl rfl rfl rfl fun _ => nofun⟩
  · have := (ob _ ((h.2.numbers j _).1 a).1 oi).1 z
    rw [← this] at z; cases z
  · rw [oi, (h.2.last j n).2 o ho, (h.1.loc.form j _ oc).1 z]

theorem test_ok {j n numbers count o} (e : s.desk.book.next j n numbers count = some o) (π) (a : j ∈ keepers o.view.list.signers ∧ o.view.counts.length = 1) :
    B.Allows C (.test j o.view π) := by
  obtain ⟨o₀, t, ho, ht, l, -, c⟩ := h.1.loc.next_later e
  have oc := (h.1.loc.opened j n o₀ ho).1
  refine ⟨(h.2.numbers j _).2 ⟨?_, by simp [numbered, l.toss], rfl⟩, a.1, a.2, (l.form.2 (by simp [c])).2.2.1⟩
  rw [numbered, l.list, l.toss]; exact (h.1.loc.called j _ oc).2.2.2.2.2.2 t ht
theorem release_ok {j n numbers count o} (e : s.desk.book.next j n numbers count = some o)
    (clr : j ∈ keepers o.view.list.signers → o.view.counts.length = 1 → (j, o.view) ∈ B.cleared) :
    B.Allows C (.send j (.release o.view) (s.listJob key o.view.list) o.chals) ∧ Inv g C C' key (s.onBook (still C Q s.desk.book (.release j n numbers count)))
      (B.sent C j (.release o.view) (s.listJob key o.view.list) o.chals) := by
  obtain ⟨o₀, t, ho, ht, l, ch, c⟩ := h.1.loc.next_later e
  obtain ⟨oc, oi, ob, -⟩ := h.1.loc.opened j n o₀ ho
  have ne : o.view.counts ≠ [] := by simp [c]
  obtain ⟨f₁, f₂, f₃, f₄⟩ := l.form.2 ne
  have lab : Under (.release o.view) o.view := .inr (.inr ⟨rfl, by simp [l.toss], ne⟩)
  have pk : Picked g key s.desk.shifts o₀.view.list t o.chals := ch ▸ h.1.picks.2 j n o₀ t ho ht
  have pk' (τ) (z : o.view.toss = some τ) : Picked g key s.desk.shifts o.view.list τ o.chals := by
    obtain rfl : t = τ := Option.some.inj (l.toss.symm.trans z)
    exact l.list ▸ pk
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (h.1.of_named (h.1.called_named oc _ List.mem_cons_self)).2.2
  obtain ⟨ρ, st⟩ := still_release (C := C) (Q := Q) hk e
  have nu : numbered o.view = tossed o₀.view.list t := by rw [numbered, l.list, l.toss]
  refine ⟨⟨(h.1.loc.called j _ oc).2.1, fun a => ?_, job_same h.2 lab ⟨fun z => by simp [l.toss] at z, pk'⟩, by simp [l.toss], ne, f₁, f₂, f₃, ?_, ?_, clr⟩, ?_⟩
  · have := (l.chain _ ((h.2.releases j _).1 a).1 (by rw [l.list])).2.2 ne
    omega
  · rw [f₄, l.list, oi]; exact (h.2.last j n).2 o₀ ho
  · have w := (h.2.numbers j _).2 ⟨(h.1.loc.called j _ oc).2.2.2.2.2.2 t ht, nofun, rfl⟩
    rw [nu, l.list]
    exact (job_same h.2 (v := tossed o₀.view.list t) (.inr (.inl ⟨rfl, nofun, rfl⟩)) ⟨nofun, fun τ z => by cases z; exact pk⟩).resolve_left
      (mt (h.2.jobs _).1.1 (ne_empty_of_mem w))
  · refine later_ok h ho l (.refl _) pk (ρ := ρ) ?_ lab rfl (by rw [← l.list]; rfl) rfl rfl rfl clr
    dsimp only at st
    rw [st]; split_ifs
    exacts [.inl rfl, .inr rfl]

variable {ν : Shares → PMF Pair}
theorem move_ok (x : Move R) : Always C (outerMove g C C' Q ν key x s) B fun r B' => Inv g C C' key r.2 B' := by
  cases x with
  | hash z => exact Wp.map_iff.2 (Wp.post_iff.2 ⟨trivial, fun _ _ => h⟩)
  | commit j a =>
    refine Wp.ite_iff.2 ⟨fun w => ?_, fun _ => h⟩
    have go (y : Name → p.Party → Pair) (hy : ∀ b ∈ s.desk.book.committed, y b = s.noise b) := commit_ok h w hy
    refine Wp.ite_iff.2 ⟨fun _ => Wp.map_iff.2 (Wp.post_iff.2 ⟨(go _ fun _ _ => rfl).1, fun _ _ => (go _ fun _ _ => rfl).2⟩), fun n => ?_⟩
    refine Wp.bind_iff.2 (Wp.map_iff.2 fun y _ => ?_)
    have := go (update s.noise a y) fun b hb => update_of_ne (by rintro rfl; exact n hb) ..
    exact Wp.map_iff.2 (Wp.post_iff.2 ⟨this.1, fun _ _ => this.2⟩)
  | release j n numbers count π =>
    refine Wp.elim_iff.2 ⟨fun _ => h, fun o e => Wp.ite_iff.2 ⟨fun a => Wp.bind_iff.2 (Wp.post_iff.2 ⟨test_ok h e π a, fun r _ => ?_⟩), fun a => ?_⟩⟩
    · have h' : Inv g C C' key s (B.after C (.test j o.view π) r) := ⟨h.1, follows_test h.2 ..⟩
      refine Wp.ite_iff.2 ⟨fun hr => ?_, fun _ => h'⟩
      have := release_ok (Q := Q) h' e fun _ _ => .inr ⟨hr, rfl⟩
      exact Wp.map_iff.2 (Wp.post_iff.2 ⟨this.1, fun _ _ => this.2⟩)
    · have := release_ok (Q := Q) h e fun b c => (a ⟨b, c⟩).elim
      exact (@Wp.ite_iff _ _ _ _ _ _ _ _ (_) ..).2 ⟨fun _ => Wp.map_iff.2 (Wp.post_iff.2 ⟨this.1, fun _ _ => this.2⟩), fun _ => h⟩
  | «show» j n i k =>
    refine Wp.elim_iff.2 ⟨fun _ => h, fun v e => Wp.map_iff.2 (Wp.post_iff.2 ⟨show_ok h e k, fun r _ => ?_⟩)⟩
    show Inv g C C' key (Prod.snd (if _ then _ else _)) B
    split_ifs
    exacts [inv_calm' h (.leave (.frees h.1.loc fun _ _ _ _ => trivial)), h]
  | late x =>
    cases x with
    | plus κ l i =>
      refine Wp.map_iff.2 fun r hr => ?_
      obtain ⟨T, gr, e⟩ := booked_plus hr
      show Inv g C C' key (s.onDesk r.2) B
      rw [e]; exact inv_calm h (.refl h.1.loc) gr
    | list j l =>
      refine Wp.bind_iff.2 fun r hr => ?_
      rcases booked_list hr with ⟨a, b⟩ | ⟨a, t, ρ, S, b⟩
      · refine Wp.ite_iff.2 ⟨fun z => by simp [a] at z, fun _ => ?_⟩
        show Inv g C C' key (s.onDesk r.2) B
        rw [b]; exact h
      · refine Wp.ite_iff.2 ⟨fun _ => Wp.map_iff.2 (Wp.post_iff.2 ⟨(list_ok h t ρ S).1, fun _ _ => ?_⟩), fun z => (z (Option.isSome_iff_ne_none.2 a)).elim⟩
        show Inv g C C' key (s.onDesk r.2) _
        rw [b]; exact (list_ok h t ρ S).2
    | number j n toss =>
      refine Wp.bind_iff.2 fun r hr => ?_
      obtain ⟨T, gr, ⟨a, b⟩ | ⟨o, chals, D, ρ, ho, z, pk, a, b⟩⟩ := booked_number h.1.keyed hr
      · refine Wp.elim_iff.2 ⟨fun _ => ?_, fun _ e => by rw [a] at e; cases e⟩
        show Inv g C C' key (s.onDesk r.2) B
        rcases b with b | b <;> rw [b]
        exacts [inv_calm h (.refl h.1.loc) gr, inv_calm h (.leave (.close h.1.loc j n)) gr]
      · refine Wp.elim_iff.2 ⟨fun e => (by rw [a] at e; cases e), fun o' e => ?_⟩
        obtain rfl := Option.some.inj (a.symm.trans e)
        refine Wp.map_iff.2 (Wp.post_iff.2 ⟨(number_ok h ho z gr pk (ρ := ρ)).1, fun _ _ => ?_⟩)
        show Inv g C C' key (s.onDesk r.2) _
        rw [b]; exact (number_ok h ho z gr pk).2
    | take j a w =>
      show Inv g C C' key (if _ then _ else _) B
      split_ifs
      exacts [inv_calm' h (h.1.loc.calm (.inl ⟨_, _, _, rfl⟩)), h]
    | close j n => exact inv_calm' h (h.1.loc.calm (.inr (.inl ⟨_, _, rfl⟩)))
    | spend j y => exact inv_calm' h (h.1.loc.calm (.inr (.inr (.inl ⟨_, _, rfl⟩))))
    | restart j => exact inv_calm' h (h.1.loc.calm (.inr (.inr (.inr ⟨_, rfl⟩))))
    | _ => exact h
theorem host_ok (x) : Always C (outerHost g C C' Q ν key x s) B fun r B' => Inv g C C' key r.2 B' := by
  rcases x with z | x
  · exact h
  cases x with
  | key => exact fun r hr => inv_key h hr
  | share y => show Inv g C C' key (if _ then _ else _) B; split_ifs with z; exacts [inv_share h y z, h]
  | make y => exact Wp.map_iff.2 fun r hr => inv_make h hr
  | hold j y => show Inv g C C' key (if _ then _ else _) B; split_ifs with z; exacts [inv_hold h z, h]
  | move x => exact move_ok h x
end Always

theorem partAlways : PartAlways := fun p R C C' Q ν g key _ => by
  refine ⟨⟨⟨Loc.first, nofun, fun _ _ e => (e rfl).elim, nofun, nofun, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨nofun, nofun⟩, nofun, nofun⟩, ?_⟩,
    fun x s B h => Always.host_ok h x⟩
  constructor <;> simp

end LargeTables.Wire.Ends
