import LargeTables.Proof.Join.Keeps.Kept.Mono

/-! # A start keeps the memory true -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}
variable {s : F.Home} {f : F.setting.Func} {j : p.Party}

theorem joinedAt_joined {rid B priv} (i n) : (joinedAt f j rid B priv).joined i n = if i = j ∧ n = f.salts.count j then some rid else f.joined i n := by
  simp only [joinedAt, Setting.put]
  by_cases e : i = j
  · subst e; by_cases e' : n = f.salts.count i <;> simp [e']
  · simp [e, update_of_ne e]
theorem joinedAt_order (t : Tidy C C' X M f) {rid} {B : F.setting.Record} {priv} {x : F.Order × (p.Party → F.Dg)} {P}
    (hB : B = (f.records rid).getD { x := .inl x, prog := P }) (hx : B.x = .inl x) (i n) :
    orderOf (joinedAt f j rid B priv) i n = if i = j ∧ n = f.salts.count j then some x.1 else orderOf f i n := by
  simp only [orderOf, joinedAt_joined]
  split_ifs with e
  · simp [joinedAt, hx]
  · cases a : f.joined i n with
    | none => rfl
    | some r =>
      obtain ⟨-, B', b, -⟩ := t.joined i n r a
      by_cases er : r = rid
      · subst er; simp [joinedAt, b, hB]
      · simp [joinedAt, update_of_ne er]

theorem Kept.start (hw : Rewrites C' M.change) (t : Tidy C C' X M f) (h : Kept C' M k₀ s f) {x : F.Order × (p.Party → F.Dg)} {next rid priv P a}
    {B : F.setting.Record} (hn : (s.stage j).next x.1 = some next) (hd : ¬ (M.dealt.isSome ∧ x.1 = .first)) (ha : f.salts.newest j = some a)
    (hB : B = (f.records rid).getD { x := .inl x, prog := P }) (hx : B.x = .inl x) :
    Kept C' M k₀ { s.at j next with runs := put (G := F.setting) s.runs j (s.salts j) (some x.1) } (joinedAt f j rid B priv) := by
  set f' := joinedAt f j rid B priv
  set s' : F.Home := { s.at j next with runs := put (G := F.setting) s.runs j (s.salts j) (some x.1) }
  have o := joinedAt_order (j := j) (priv := priv) t hB hx
  have free : orderOf f j (f.salts.count j) = none := by simp [orderOf, t.fresh j _ (.inr ⟨rfl, by simp [ha]⟩)]
  have keep {i n y} (e : orderOf f i n = some y) : orderOf f' i n = some y := by
    rw [o, if_neg, e]; rintro ⟨rfl, rfl⟩; simp [free] at e
  have back {i n y} (e : orderOf f' i n = some y) : (i = j ∧ n = f.salts.count j ∧ y = x.1) ∨ orderOf f i n = some y := by
    rw [o] at e; split_ifs at e with c
    · exact .inl ⟨c.1, c.2, (Option.some.inj e).symm⟩
    · exact .inr e
  have holds {i y g} (e : Holds f i y g) : Holds f' i y g := let ⟨n, a, b⟩ := e; ⟨n, keep a, b⟩
  have stj : s'.stage j = next := update_self ..
  have sti {i} (e : i ≠ j) : s'.stage i = s.stage i := update_of_ne e ..
  have later {i} (e : i ≠ j) : Later i f f' := ⟨fun n => by rw [joinedAt_joined, if_neg fun c => e c.1], fun n => by rw [o, if_neg fun c => e c.1],
    fun _ _ h => h, fun _ _ h => h⟩
  have sj := h.stage j
  -- The three cases of a start.
  have cases : (s.stage j = .idle ∧ x.1 = .first ∧ next = .joined) ∨ (∃ l o₁ y, s.stage j = .opened l o₁ y ∧ x.1 = .second l.first y ∧ next = .second l o₁) ∨
      ∃ kid m, s.stage j = .stored kid ∧ (x.1 = .attempts kid m ∨ x.1 = .kits kid m) ∧ next = .stored kid := by
    revert hn; cases s.stage j <;> cases x.1 <;> simp only [Stage.next, reduceCtorEq, false_imp_iff, Option.some.injEq, Option.ite_none_right_eq_some]
    · rintro rfl; simp
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact .inr (.inl ⟨_, _, _, rfl, rfl, rfl⟩)
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨rfl, rfl⟩; simp
  have stored {i kid} : s'.stage i = .stored kid ↔ s.stage i = .stored kid := by
    by_cases e : i = j
    · subst e; rw [stj]; rcases cases with ⟨a, -, c⟩ | ⟨l, o₁, y, a, -, c⟩ | ⟨k, m, a, -, c⟩ <;> simp [a, c]
    · rw [sti e]
  have none₁ (e : x.1 = .first) (n y) : orderOf f j n ≠ some y := by
    rcases cases with ⟨a, -, -⟩ | ⟨l, o₁, z, -, b, -⟩ | ⟨k, m, -, b | b, -⟩
    · rw [a] at sj; simp [orderOf, sj n]
    all_goals simp [e] at b
  have opened {g z} (e : x.1 = .second g z) : Holds f j .first g ∧ ∀ n y, orderOf f j n = some y → y = .first := by
    rcases cases with ⟨-, b, -⟩ | ⟨l, o₁, z, a, b, -⟩ | ⟨k, m, -, b | b, -⟩
    any_goals simp [e] at b
    rw [a] at sj; exact ⟨b.1 ▸ sj.2.1, sj.2.2.2.2.2.2⟩
  refine ⟨h.salts, fun i n y e => ?_, fun i => ?_, fun i n n' a b => ?_, fun i n n' g y g' y' a b => ?_, fun i n g y a => ?_, fun i n kid m a => ?_,
    fun e => ?_, fun e => ?_, fun key e => ?_⟩
  · by_cases c : i = j ∧ n = s.salts j
    · obtain ⟨rfl, rfl⟩ := c
      rw [o, if_pos ⟨rfl, h.salts i⟩, ← e]; simp [s', Setting.put]
    · refine keep (h.runs i n y ?_)
      rw [← e]; simp only [s', Setting.put]
      by_cases c' : i = j
      · subst c'; rw [update_self, update_of_ne fun u => c ⟨rfl, u⟩]
      · rw [update_of_ne c']
  · by_cases c : i = j
    · subst c; rw [stj]
      rcases cases with ⟨a, b, rfl⟩ | ⟨l, o₁, y, a, b, rfl⟩ | ⟨k, m, a, -, rfl⟩
      · refine ⟨by simpa [b] using hd, fun n y e => ?_⟩
        rcases back e with u | u
        exacts [u.2.2.trans b, absurd u (none₁ b n y)]
      · rw [a] at sj
        obtain ⟨r₁, r₂, r₃, r₄, r₅, ⟨v, r₆, rfl⟩, r₇⟩ := sj
        refine ⟨r₁, holds r₂, r₃, r₄, r₅, ⟨v, r₆, f.salts.count i, by rw [o, if_pos ⟨rfl, rfl⟩, b]⟩, fun n y e => ?_⟩
        rcases back e with u | u
        · rw [u.2.2, b]; rfl
        · rw [r₇ n y u]; rfl
      · rw [a] at sj; exact sj
    · rw [sti c]; exact StageOk.later (s := s) (s' := s') hw t (later c) id (fun _ a => a) (h.stage i)
  · rcases back a with u | u <;> rcases back b with v | v
    · exact u.2.1.trans v.2.1.symm
    · exact absurd (u.1 ▸ v) (none₁ u.2.2.symm _ _)
    · exact absurd (v.1 ▸ u) (none₁ v.2.2.symm _ _)
    · exact h.firsts i n n' u v
  · rcases back a with u | u <;> rcases back b with v | v
    · exact u.2.1.trans v.2.1.symm
    · cases (opened u.2.2.symm).2 _ _ (u.1 ▸ v)
    · cases (opened v.2.2.symm).2 _ _ (v.1 ▸ u)
    · exact h.seconds i n n' g y g' y' u v
  · rcases back a with u | u
    exacts [u.1 ▸ holds (opened u.2.2.symm).1, holds (h.carries i n g y u)]
  · have : (i = j ∧ (x.1 = .attempts kid m ∨ x.1 = .kits kid m)) ∨ orderOf f i n = some (.attempts kid m) ∨ orderOf f i n = some (.kits kid m) :=
      a.elim (fun a => (back a).elim (fun u => .inl ⟨u.1, .inl u.2.2.symm⟩) fun u => .inr (.inl u))
        fun a => (back a).elim (fun u => .inl ⟨u.1, .inr u.2.2.symm⟩) fun u => .inr (.inr u)
    rcases this with ⟨rfl, u⟩ | u
    · rw [stj]
      rcases cases with ⟨-, b, -⟩ | ⟨l, o₁, z, -, b, -⟩ | ⟨k, m', -, b, rfl⟩
      · simp [b] at u
      · simp [b] at u
      · rcases b with b | b <;> simp [b] at u <;> rw [u.1]
    · exact stored.2 (h.items i n kid m u)
  · obtain ⟨i, g, y, g₂, a⟩ := h.seeded e; exact ⟨i, g, y, g₂, holds a⟩
  · obtain ⟨a, b, c⟩ := h.made e
    refine ⟨a, fun u => let ⟨i, g, y⟩ := b u; ⟨i, g, stored.2 y⟩, fun i kid u => ?_⟩
    obtain ⟨c₁, g, y, g₂, c₂, c₃, c₄, c₅⟩ := c i kid (stored.1 u)
    exact ⟨c₁, g, y, g₂, c₂, holds c₃, holds c₄, c₅⟩
  · obtain ⟨a, b, c, d, u⟩ := h.dealt key e
    have st : ∃ kid m, s.stage j = .stored kid ∧ (x.1 = .attempts kid m ∨ x.1 = .kits kid m) := by
      rcases cases with ⟨-, b, -⟩ | ⟨l, o₁, z, a, -, -⟩ | ⟨k, m, a, b, -⟩
      · exact absurd ⟨by simp [e], b⟩ hd
      · rw [a] at sj; simp [sj.1] at e
      · exact ⟨k, m, a, b⟩
    obtain ⟨kid, m, st, hx'⟩ := st
    refine ⟨a, b, c, fun i n y v => (back v).elim (fun v => ?_) (d i n y), u.elim (fun u => by simp [u.1 j] at st) fun u => .inr ⟨fun i => stored.2 (u.1 i), u.2⟩⟩
    rw [v.2.2]; rcases hx' with w | w <;> simp [w, size?]

end LargeTables.Run.Over
