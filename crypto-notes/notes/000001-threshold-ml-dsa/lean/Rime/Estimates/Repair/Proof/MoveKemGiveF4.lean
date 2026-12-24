import Rime.Estimates.Repair.Proof.MoveKemGiveF2
import Rime.Estimates.Repair.Proof.MoveKemGiveF3
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} [M : Caps] (c : Win)
theorem couple_give_corruptF (s : Over G) (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ)
    (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T)) (g : GoodF s b.1 A B)
    (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) (hq : ¬ Honest q) :
    LC law3 law5 ((side (.mend h gid (.coin (number i) (number q) ek)) >>= fun v => restL s n gid i q m k (G.W.kem.enc ek v)).serve down t)
      A ((up ((some ∘ G.W.kem.enc ek) <$> side (.mend h gid (.coin (number i) (number q) ek))) >>= fun c' => match c' with
        | some c' => up (restL s n gid i q m k c') | none => pure (none, s)).serve (downL false c) (t, b)) B PostF := by
  have hz : markF (T := T) (.inl (.mend h gid (.coin (number i) (number q) ek))) = false := by
    simp only [markF, isKey, Bool.or_false, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
    simp only [Shaped]; rw [if_neg]; rintro ⟨-, q', hq', e⟩
    have : q' = q := Fin.ext (by unfold number at e; omega)
    exact hq (this ▸ hq')
  have same : A (.inl (.mend h gid (.coin (number i) (number q) ek))) = B (.inl (.inl (.mend h gid (.coin (number i) (number q) ek)))) :=
    g.same _ fun hm => by rw [g.moved hm] at hz; cases hz
  have gs : ∀ cc : G.W.kem.CT × Key, sentAfter s n gid i q m k cc.1 = s := fun cc => sentAfter_corrupt s n gid i q m k _ hq
  rw [side_bind_serve]
  show LC law3 law5 _ A ((call (Sum.inl (Sum.inl (Spot.mend h gid (.coin (number i) (number q) ek)))) : Prog (Z5 T) (V5 T) Key) >>=
    fun v => (up (restL s n gid i q m k (G.W.kem.enc ek v))).serve (downL false c) (t, b)) B PostF
  cases e : A (.inl (.mend h gid (.coin (number i) (number q) ek))) with
  | some v =>
    exact (LC.set (z := (Sum.inl (Spot.mend h gid (.coin (number i) (number q) ek)) : Z3 T))
      (z' := (Sum.inl (Sum.inl (Spot.mend h gid (.coin (number i) (number q) ek))) : Z5 T))
      (I := fun v₁ t₁ v₁' t₁' => v = v₁ ∧ v = v₁' ∧ A = t₁ ∧ B = t₁') e (same ▸ e) ⟨rfl, rfl, rfl, rfl⟩).bind
      fun _ _ _ _ ⟨e1, e2, e3, e4⟩ => by
        subst e1 e2 e3 e4; exact couple_restF c s n gid i q m k _ t b A B (by rw [gs]; exact g) ag
  | none =>
    refine (LC.fresh (z := (Sum.inl (Spot.mend h gid (.coin (number i) (number q) ek)) : Z3 T))
      (z' := (Sum.inl (Sum.inl (Spot.mend h gid (.coin (number i) (number q) ek))) : Z5 T)) (f := fun v : Key => v) e (same ▸ e)
      (by exact PMF.map_id _) (I := fun v₁ t₁ v₁' t₁' => v₁ = v₁' ∧ t₁ = update A (.inl (Spot.mend h gid (.coin (number i) (number q) ek))) (some v₁) ∧
        t₁' = update B (.inl (.inl (Spot.mend h gid (.coin (number i) (number q) ek)))) (some v₁')) fun v => ⟨rfl, by convert rfl, by convert rfl⟩).bind
      fun v A₁ v' B₁ ⟨e1, e2, e3⟩ => ?_
    subst e1 e2 e3
    refine couple_restF c s n gid i q m k _ t b _ _ (by rw [gs]; exact g.setSame hz v) fun o => ?_
    rw [update_of_ne (by simp), update_of_ne (by simp)]; exact ag o
theorem GoodF.label_key {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : GoodF s bk A B) {d₁ d₂ : Gift G}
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
theorem GoodF.count_lt {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : GoodF s bk A B) {d : Gift G}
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
theorem GoodF.ek {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : GoodF s bk A B) {d : Gift G} {l : Lab G}
    (hl : label s d = some l) : ∃ x, B (.inr (.inl l)) = some x ∧ (G.W.kem.gen x).1 = d.2.2.2.2 := by
  obtain ⟨y, hy, a, b', c', rfl⟩ := label_some hl
  obtain ⟨-, x, hx, k⟩ := g.shown y hy
  rw [a, b'] at hx
  exact ⟨x, hx, k.trans c'⟩
omit M in
theorem sentOf_new {s₁ : Over G} {m : ℕ} (hsent : s₁.sent.find? (·.m = m) = none) (n : ℕ) (gid : Dig) (i q : Party G) (k : ℕ)
    (ct : G.W.kem.CT) : sentOf s₁ n gid i q m k ct = ⟨m, k, gid, i, q, ct, n⟩ := by
  unfold sentOf; rw [hsent]; rfl
omit M in
theorem law_pair (l : Lab G) (d : Gift G) (m : ℕ) :
    (law5 (T := T) (.inr (.inr (l, d)))).map (fun y : Key × Key => (y.1, y.2)) =
      (law3 (T := T) (.inl (coinCell d))).bind fun a : Key => (law3 (T := T) (.inl (Spot.key m))).map fun b : Key => (a, b) := by
  show (unif (Key × Key)).map (fun y : Key × Key => (y.1, y.2)) = (unif Key).bind fun a => (unif Key).map fun b => (a, b)
  have := Reprogram.unif_prod (A := Key) (B := Key) fun p => PMF.pure p
  rw [PMF.bind_pure] at this
  rw [show (fun y : Key × Key => (y.1, y.2)) = id from rfl, PMF.map_id, this]
  rfl
end Rime.Estimates.Repair.Moves.Kem
