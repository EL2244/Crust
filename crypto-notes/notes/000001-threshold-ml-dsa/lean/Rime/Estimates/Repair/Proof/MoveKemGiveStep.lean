import Rime.Estimates.Repair.Proof.MoveKemRel
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} [M : Caps] (c : Win)
omit M in
theorem label_some {s : Over G} {d : Gift G} {l : Lab G} (h : label s d = some l) :
    ∃ y ∈ s.shown, y.1 = d.2.1 ∧ y.2.1 = d.2.2.2.1 ∧ y.2.2.1 = d.2.2.2.2 ∧ l = (y.2.2.2, d.2.1, d.2.2.2.1) := by
  unfold label at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  have m := List.mem_of_find?_eq_some hy
  have p := List.find?_some hy
  simp only [decide_eq_true_eq, Prod.mk.injEq] at p
  exact ⟨y, List.mem_reverse.1 m, p.1, p.2.1, p.2.2, rfl⟩
theorem Good.label_key {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : Good s bk A B) {d₁ d₂ : Gift G}
    {l : Lab G} (h₁ : label s d₁ = some l) (h₂ : label s d₂ = some l) : (d₁.2.1, d₁.2.2.2) = (d₂.2.1, d₂.2.2.2) := by
  obtain ⟨y₁, m₁, a₁, b₁, c₁, rfl⟩ := label_some h₁
  obtain ⟨y₂, m₂, a₂, b₂, c₂, e⟩ := label_some h₂
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  obtain ⟨-, x₁, hx₁, k₁⟩ := g.shown y₁ m₁
  obtain ⟨-, x₂, hx₂, k₂⟩ := g.shown y₂ m₂
  rw [a₁, b₁, e1, e2, e3, ← a₂, ← b₂, hx₂] at hx₁
  cases hx₁
  have ek : d₁.2.2.2.2 = d₂.2.2.2.2 := by rw [← c₁, ← c₂, ← k₁, k₂]
  exact Prod.ext e2 (Prod.ext e3 ek)
theorem Good.count_lt {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : Good s bk A B) {d : Gift G}
    {l : Lab G} (hd : d ∈ s.gifts) (hl : label s d = some l) (hnew : bk.again l d = none) : bk.count l < M.perKey := by
  have notmade : ∀ e ∈ bk.made, ¬ (e.1 = l ∧ e.2.1 = d) := fun e he h => by
    unfold Lasting.Book.again at hnew
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hnew
    exact hnew e he (by simpa using h)
  let F := bk.made.filter fun e => e.1 = l
  have h1 : (F.map fun e => (e.1, e.2.1)).Nodup :=
    (List.Sublist.map (fun e : Lab G × Gift G × G.W.kem.CT × Key => (e.1, e.2.1)) (List.filter_sublist (l := bk.made))).nodup g.nodup
  have nodupS : (F.map (·.2.1)).Nodup := by
    rw [show F.map (·.2.1) = (F.map fun e => (e.1, e.2.1)).map Prod.snd by simp [List.map_map]]
    refine h1.map_on fun a ha b hb e => Prod.ext ?_ e
    obtain ⟨ea, hea, rfl⟩ := List.mem_map.1 ha; obtain ⟨eb, heb, rfl⟩ := List.mem_map.1 hb
    have := (List.mem_filter.1 hea).2; have := (List.mem_filter.1 heb).2
    simp_all
  have sub : d :: F.map (·.2.1) ⊆ s.gifts.filter fun y => (y.2.1, y.2.2.2) = (d.2.1, d.2.2.2) := by
    intro d' hd'
    rcases List.mem_cons.1 hd' with rfl | h
    · simp [hd]
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      have he' := List.mem_filter.1 he
      obtain ⟨h1, h2, -⟩ := g.made e he'.1
      have el : e.1 = l := by simpa using he'.2
      rw [el] at h2
      simpa [List.mem_filter, h1] using g.label_key h2 hl
  have nd : (d :: F.map (·.2.1)).Nodup := by
    refine List.nodup_cons.2 ⟨fun h => ?_, nodupS⟩
    obtain ⟨e, he, e2⟩ := List.mem_map.1 h
    exact notmade e (List.mem_filter.1 he).1 ⟨by simpa using (List.mem_filter.1 he).2, e2⟩
  have len := (List.subperm_of_subset nd sub).length_le
  have cap := g.cap d
  rw [List.countP_eq_length_filter] at cap
  have cnt : bk.count l = F.length := by
    unfold Lasting.Book.count; rw [List.countP_eq_length_filter]; convert rfl
  simp only [List.length_cons, List.length_map] at len
  omega
theorem downL_enc_again (real : Bool) (l : Lab G) (d : Gift G) (t₁ : Still.State T) (b : Bk G × Unit) {y : G.W.kem.CT × Key}
    (h : b.1.again l d = some y) : downL real c (.inl (.inl (.enc l d))) (t₁, b) = pure (some y, t₁, b) := by
  obtain ⟨bk, ⟨⟩⟩ := b
  rw [downL_last]
  unfold lastHost lastingG lasting
  simp only [Lasting.serve]
  rw [h]; rfl
theorem downL_enc_new (l : Lab G) (d : Gift G) (t₁ : Still.State T) (b : Bk G × Unit) (h : b.1.again l d = none)
    (hc : l ∈ b.1.keys ∧ b.1.count l < M.perKey) : downL true c (.inl (.inl (.enc l d))) (t₁, b) =
      (call (Sum.inr (Sum.inl l)) : Prog (Z5 T) (V5 T) Dig) >>= fun x =>
        (call (Sum.inr (Sum.inr (l, d))) : Prog (Z5 T) (V5 T) (Key × Key)) >>= fun m =>
          pure (some (G.W.kem.enc (G.W.kem.gen x).1 m.1), t₁,
            ({ b.1 with made := b.1.made ++ [(l, d, G.W.kem.enc (G.W.kem.gen x).1 m.1)] }, ())) := by
  obtain ⟨bk, ⟨⟩⟩ := b
  rw [downL_last]
  unfold lastHost lastingG lasting
  simp only [Lasting.serve]
  rw [h]; dsimp only; rw [if_pos hc]; rfl
omit M in
def restL (s₁ : Over G) (n : ℕ) (gid : Dig) (i q : Party G) (m k : ℕ) (c : G.W.kem.CT × Key) : Mid T (Option (Parcel G) × Over G) :=
  let old := s₁.sent.find? (·.m = m); let o : Sent G := old.getD ⟨m, k, gid, i, q, c.1, n⟩
  let s₂ := if Honest q ∧ old.isNone then { s₁ with sent := s₁.sent ++ [o] } else s₁
  do let x := (← below (.spare n none q)).getD []; let y := hide x (← plain c.2 gid i q c.1)
     pure (if y = x then none else some (c.1, y), s₂)
omit M in
theorem give_eq (s₁ : Over G) (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ) :
    give (T := T) 1 s₁ n h gid i q ek m k = if G.W.kem.valid ek then
      side (.mend h gid (.coin (number i) (number q) ek)) >>= fun v => restL s₁ n gid i q m k (G.W.kem.enc ek v) else pure (none, s₁) := by
  unfold give restL; rfl
omit M in
theorem lastGive_eq (s₁ : Over G) (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ) :
    lastGive (T := T) s₁ n h gid i q ek m k = if G.W.kem.valid ek then
      (if Honest q then kem (.enc (k, gid, q) (h, gid, i, q, ek))
        else up ((some ∘ G.W.kem.enc ek) <$> side (.mend h gid (.coin (number i) (number q) ek)))) >>= fun c =>
        match c with | some c => up (restL s₁ n gid i q m k c) | none => pure (none, s₁)
      else pure (none, s₁) := by
  unfold lastGive restL; split_ifs <;> rfl
end Rime.Estimates.Repair.Moves.Kem
