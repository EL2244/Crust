import Refine.Stateless.Proof.Forger.Local
/-! # The points of cookies and MACs name their facts, and the seals by names agree with the keys on what was reported -/
noncomputable section
namespace Refine.Stateless.Code.Forger
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open Refine.Nunatak.Code (Holder)
open nunatak_stateless (Abort)

/-! ## Offered facts are small -/

/-- Each value that the reader gives meets P. -/
def Post {α : Type} (r : Reader α) (P : α → Prop) : Prop := ∀ x a y, r.run x = some (a, y) → P a
theorem Post.bind {α β : Type} {r : Reader α} {f : α → Reader β} {P Q} (h : Post r P) (hf : ∀ a, P a → Post (f a) Q) :
    Post (r >>= f) Q := fun x c y e => by
  obtain ⟨⟨a, z⟩, e₁, e₂⟩ := Option.bind_eq_some_iff.1 (show (r.run x).bind _ = _ from e)
  exact hf a (h x a z e₁) z c y e₂
theorem Post.any {α : Type} (r : Reader α) : Post r fun _ => True := fun _ _ _ _ => trivial
theorem Post.pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Post (pure a) P := fun _ _ _ e => by cases e; exact h
theorem Post.fail {α : Type} {P : α → Prop} : Post failure P := fun _ _ _ e => by cases e
theorem Post.map {α β : Type} {r : Reader α} {f : α → β} {P Q} (h : Post r P) (hf : ∀ a, P a → Q (f a)) : Post (f <$> r) Q := by
  rw [← bind_pure_comp]; exact h.bind fun a x => .pure (hf a x)
theorem post_word : Post word (· < 2 ^ 32) := fun _ _ _ => word_lt
theorem post_told : Post readTold Told.Small := by
  refine (Post.any _).bind fun k _ => post_word.bind fun ν h => ?_
  split
  exacts [(Post.any _).map fun _ _ => h, post_word.map fun _ x => ⟨h, x⟩, .pure h, .fail]
theorem post_offered : Post readOffered (·.fact.Small) := by
  refine post_told.bind fun f h => (Post.any _).bind fun k _ => ?_
  split
  exacts [(Post.any _).map fun _ _ => h, (Post.any _).bind fun _ _ => (Post.any _).bind fun _ _ => .pure h, .fail]
theorem post_times {α : Type} {r : Reader α} {P} (h : Post r P) (cap : ℕ) : Post (times cap r) (∀ a ∈ ·, P a) :=
  fun _ _ _ e => (times_all (fun x y a => h x a y) e).2
theorem started_small {b rq s l} (h : started b rq = some (s, l)) : ∀ x ∈ l, x.fact.Small := by
  unfold started at h
  split at h
  swap; · cases h
  rename_i s' l' e
  split at h <;> cases h
  obtain ⟨⟨a, y⟩, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
  split at e₂ <;> cases e₂
  refine (?_ : Post _ fun a => ∀ s l, a = Asked.start s l → ∀ x ∈ l, x.fact.Small) _ _ _ e₁ s l rfl
  refine (Post.any _).bind fun _ _ => (Post.any _).bind fun k _ => ?_
  split
  · exact (Post.any _).bind fun _ _ => (post_times post_offered _).bind fun _ x => .pure fun _ _ e => by cases e; exact x
  · exact (Post.any _).bind fun _ _ => (Post.any _).bind fun _ _ => .pure nofun
  · exact (Post.any _).bind fun _ _ => (Post.any _).bind fun _ _ => (Post.any _).bind fun _ _ => .pure nofun
  · exact .fail

/-! ## Points -/

variable {J : Party} {M : Names}
theorem code_inj {mu mu' : Bytes} {f f' : Told} (m : mu.length = 64) (m' : mu'.length = 64) (h : f.Small) (h' : f'.Small)
    (e : codeOf M mu f = codeOf M mu' f') : mu = mu' ∧ f = f' := (seals M 0 0 0).code_inj (m.trans m'.symm) h h' e
variable (J M) in
/-- The points that fetch asks for. -/
def points (made : List (ℕ × Bytes × Told)) : List Point := made.flatMap fun x => cookieAt M x.1 x.2.1 x.2.2 ::
  ((List.range 4).filter fun e => e ≠ x.1 ∧ e ≠ J.val).map (macAt M x.1 · x.2.1 x.2.2)
variable {made : List (ℕ × Bytes × Told)} {mu : Bytes} {f : Told} {o e : ℕ}
theorem points_mono {made'} (h : made ⊆ made') : points J M made ⊆ points J M made' := fun _ x =>
  let ⟨y, a, b⟩ := List.mem_flatMap.1 x; List.mem_flatMap.2 ⟨y, h a, b⟩
theorem cookie_mem (h : (e, mu, f) ∈ made) : cookieAt M e mu f ∈ points J M made := List.mem_flatMap.2 ⟨_, h, .head _⟩
theorem mac_mem (h : (o, mu, f) ∈ made) (l : e < 4) (x : e ≠ o) (y : e ≠ J.val) : macAt M o e mu f ∈ points J M made :=
  List.mem_flatMap.2 ⟨_, h, .tail _ (List.mem_map.2 ⟨e, by simp [l, x, y], rfl⟩)⟩
theorem cookie_new (H : Sound J made) (l : e < 4) (m : mu.length = 64) (s : f.Small) (h : (e, mu, f) ∉ made) :
    cookieAt M e mu f ∉ points J M made := by
  intro x
  obtain ⟨⟨o, mu', f'⟩, a, b⟩ := List.mem_flatMap.1 x
  obtain ⟨h₁, -, h₃, h₄⟩ := H _ a
  rcases List.mem_cons.1 b with b | b
  · simp only [cookieAt, cookieName, Prod.mk.injEq, List.cons.injEq, Fin.ext_iff, Fin.val_ofNat] at b h₁
    obtain ⟨rfl, rfl⟩ := code_inj m h₃ s h₄ b.2.2
    obtain rfl : e = o := by omega
    exact h a
  · obtain ⟨_, -, b⟩ := List.mem_map.1 b
    simp [cookieAt, cookieName, macAt, pairName] at b
theorem mac_new (H : Sound J made) (l : o < 4) (m : mu.length = 64) (s : f.Small) (h : (o, mu, f) ∉ made) :
    macAt M o e mu f ∉ points J M made := by
  intro x
  obtain ⟨⟨o', mu', f'⟩, a, b⟩ := List.mem_flatMap.1 x
  obtain ⟨h₁, -, h₃, h₄⟩ := H _ a
  rcases List.mem_cons.1 b with b | b
  · simp [cookieAt, cookieName, macAt, pairName] at b
  · obtain ⟨e', -, b⟩ := List.mem_map.1 b
    simp only [macAt, Prod.mk.injEq] at b h₁
    obtain ⟨b, c⟩ := List.append_inj' (List.append_inj' b.2.2 (by simp)).1 (by simp)
    obtain ⟨rfl, rfl⟩ := code_inj h₃ m h₄ s b
    obtain rfl : o' = o := Nunatak.le_inj (n := 4) (by omega) (by omega) c
    exact h a

/-! ## The two seals -/

variable (J) in
/-- The holder keeps the keys d of the honest parties under their names. -/
def Keyed (d : Drawn) (keys : List (Bytes × (Fin 32 → Fin 256))) : Prop :=
  (∀ e < 4, e ≠ J.val → keys.lookup (cookieName e) = some (d.1 (.ofNat _ e))) ∧ ∀ i < 4, ∀ l < 4, i ≠ l → i ≠ J.val → l ≠ J.val →
    keys.lookup (pairName i l) = some (d.2 (.ofNat _ (min i l)) (.ofNat _ (max i l)))
variable (J M) in
/-- The tags on the points of the reported facts. -/
def table (S : Holder) (made : List (ℕ × Bytes × Told)) : List (Point × Bytes) :=
  (points J M made).map fun p => (p, (S.mac M.mac p.1 p.2.1 p.2.2).getD [])
theorem lookup_map {α β : Type} [BEq α] [LawfulBEq α] (v : α → β) (l : List α) (p : α) :
    (l.map fun p => (p, v p)).lookup p = if p ∈ l then some (v p) else none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases e : p = x
    · subst e; simp
    · simp [List.lookup_cons, beq_false_of_ne e, ih, e]
variable {d : Drawn} {S : Holder} {pair : Party → Fin 32 → Fin 256} {y : Bytes} (K : Keyed J d S.keys)
/-- The value under a name: the holder's on a point of the table, and else not y. -/
theorem read_table {p : Point} (l : p.1.length < 32) {w : Fin 32 → Fin 256} (e : S.mac M.mac p.1 p.2.1 p.2.2 = some (.ofFn w)) :
    let v := List.ofFn ((byName J M pair (table J M S made) y).mac p.1 p.2.1 p.2.2)
    (p ∈ points J M made → v = .ofFn w) ∧ (p ∉ points J M made → v ≠ y) := by
  simp only [byName, if_pos l, table, lookup_map]
  refine ⟨fun h => ?_, fun h x => ?_⟩
  · rw [if_pos h, e]; congr 1; funext i
    show (List.ofFn w)[i]! = w i
    rw [getElem!_pos _ i (by simp)]; exact List.getElem_ofFn _
  · rw [if_neg h] at x
    have := congrArg (·[0]!) x
    simp at this
include K in
theorem cookie_vals (l : e < 4) (h : e ≠ J.val) :
    S.mac M.mac (cookieAt M e mu f).1 (cookieAt M e mu f).2.1 (cookieAt M e mu f).2.2 = some ((seals M J pair d).cookieOf mu e f) ∧
    (cookieAt M e mu f ∈ points J M made → (byName J M pair (table J M S made) y).cookieOf mu e f = (seals M J pair d).cookieOf mu e f) ∧
    (cookieAt M e mu f ∉ points J M made → (byName J M pair (table J M S made) y).cookieOf mu e f ≠ y) := by
  have x : S.mac M.mac (cookieAt M e mu f).1 (cookieAt M e mu f).2.1 (cookieAt M e mu f).2.2 =
      some ((seals M J pair d).cookieOf mu e f) := by
    rw [Holder.mac, show (cookieAt M e mu f).1 = cookieName e from rfl, K.1 e l h]; rfl
  exact ⟨x, read_table (p := cookieAt M e mu f) (by simp [cookieAt, cookieName]) x⟩
include K in
theorem mac_vals {z : ℕ} (hz : z = o ∨ z = e) (lo : o < 4) (le' : e < 4) (ne : o ≠ e) (ho : o ≠ J.val) (he : e ≠ J.val) :
    S.mac M.mac (macAt M o e mu f).1 (macAt M o e mu f).2.1 (macAt M o e mu f).2.2 = some ((seals M J pair d).directed mu z o e f) ∧
    (macAt M o e mu f ∈ points J M made →
      (byName J M pair (table J M S made) y).directed mu z o e f = (seals M J pair d).directed mu z o e f) ∧
    (macAt M o e mu f ∉ points J M made → (byName J M pair (table J M S made) y).directed mu z o e f ≠ y) := by
  have p₁ : (seals M J pair d).pair z (if z = o then e else o) = .ofFn (d.2 (.ofNat _ (min o e)) (.ofNat _ (max o e))) := by
    rcases hz with rfl | rfl <;> simp [seals, ho, he, ne.symm, min_comm, max_comm]
  have p₂ : (byName J M pair (table J M S made) y).pair z (if z = o then e else o) = pairName o e := by
    rcases hz with rfl | rfl <;> simp [byName, pairName, ho, he, ne.symm, min_comm, max_comm]
  have x : S.mac M.mac (macAt M o e mu f).1 (macAt M o e mu f).2.1 (macAt M o e mu f).2.2 =
      some ((seals M J pair d).directed mu z o e f) := by
    rw [Holder.mac, show (macAt M o e mu f).1 = pairName o e from rfl, K.2 o lo e le' ne ho he, Seals.directed, p₁]; rfl
  refine ⟨x, ?_⟩
  rw [Seals.directed, p₂]
  exact read_table (p := macAt M o e mu f) (by simp [macAt, pairName]) x
theorem mac_own {z : ℕ} {l} (hz : z = o ∨ z = e) (ne : o ≠ e) (h : o = J.val ∨ e = J.val) :
    (byName J M pair l y).directed mu z o e f = (seals M J pair d).directed mu z o e f := by
  rcases hz with rfl | rfl <;> rcases h with rfl | rfl <;> simp [Seals.directed, byName, seals, Seals.code, ne, ne.symm]
include K in
theorem agree (H : Sound J made) : Agree (seals M J pair d) (byName J M pair (table J M S made) y) made := by
  rintro ⟨o, mu, f⟩ x
  obtain ⟨h₁, h₂, -⟩ := H _ x
  dsimp only at h₁ h₂ ⊢
  rw [Seals.report, Seals.report, (cookie_vals K h₁ h₂).2.1 (cookie_mem x)]
  congr 1
  refine List.flatMap_congr fun e he => ?_
  split
  · rfl
  · rename_i ne
    by_cases j : e = J.val
    · exact (mac_own (.inl rfl) (Ne.symm ne) (.inr j)).symm
    · exact ((mac_vals K (.inl rfl) h₁ (List.mem_range.1 he) (Ne.symm ne) h₂ j).2.1 (mac_mem x (List.mem_range.1 he) ne j)).symm

end Refine.Stateless.Code.Forger
