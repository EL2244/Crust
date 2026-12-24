import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Plan
import MoulinMajority.Sealed.OnBytes.Tables.Atoms
/-! # Spellings of inputs, labels and tasks -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
set_option exponentiation.threshold 2100
/-- An input by its function, its key, its label and its parts. -/
inductive Spelt | h (w : String) (parts : List Bytes) | x (w : String) (parts : List Bytes) | p (key : Bytes) (w : String) (parts : List Bytes)
def Spelt.fn : Spelt → Fun | h w l => hashIn w l | x w l => xofIn w l | p k w l => .prf k (label w) (encode l)
def words : List String := ["rid", "view", "sign", "private", "run", "echo", "view tag", "failed tag", "sealed draw", "sealed nonce", "sealed secret",
  "sealed seed", "key", "seed", "sealed tag hash", "view stream", "failed stream", "audit", "point", "deal", "show pad", "round pad", "field pad", "dither",
  "cohort", "task", "pair", "sealed coins", "source", "draw", "pad"]
def Spelt.Good : Spelt → Prop | h w l | x w l | p _ w l => w ∈ words ∧ Brief l
theorem words_apart : (words.map label).Nodup ∧ ∀ w ∈ words, (label w).length < 64 := by decide +kernel
theorem word_eq {w w' : String} (a : w ∈ words) (b : w' ∈ words) (e : label w = label w') : w = w' := List.inj_on_of_nodup_map words_apart.1 a b e
theorem Brief.inj {l l' : List Bytes} (h : Brief l) (e : encode l = encode l') : l = l' := encode_inj _ _ (encode_short h.1.le h.2) e
theorem Spelt.fn_inj {s s' : Spelt} (a : s.Good) (b : s'.Good) (e : s.fn = s'.fn) : s = s' := by
  cases s <;> cases s' <;> simp only [Spelt.fn, hashIn, xofIn, Fun.hash.injEq, Fun.g.injEq, Fun.prf.injEq, reduceCtorEq] at e
  · have := encode_inj _ _ (encode_short (by have := a.2.1; simp only [List.length_cons]; omega) fun p m => (List.mem_cons.1 m).elim
      (fun u => u ▸ (words_apart.2 _ a.1).trans (by norm_num)) (a.2.2 p)) e
    obtain ⟨e₁, rfl⟩ := List.cons.inj this
    rw [word_eq a.1 b.1 e₁]
  · rw [word_eq a.1 b.1 e.1, a.2.inj e.2]
  · rw [e.1, word_eq a.1 b.1 e.2.1, a.2.inj e.2.2]

/-! ## Labels -/
def two (n : Labels G) : Bytes × Bytes := (inTwo n).getD ([], [])
def both (n : Labels G) : Bytes × Bytes := (inParts n).getD ([], [])
/-- Both numbers name a place. -/
def Placed (n : Labels G) : Prop := ∃ a b, n = (.inl a, .inl b) ∧ a ≤ 256 ∧ b ≤ 256
theorem map_some {o : Option (Bytes × Bytes)} {F : Bytes × Bytes → Fun} {f} (e : o.map F = some f) : o.isSome ∧ F (o.getD ([], [])) = f := by
  cases o with
  | none => cases e
  | some y => exact ⟨rfl, Option.some.inj e⟩
theorem two_short (n : Labels G) : (two n).1.length ≤ 2 ∧ (two n).2.length ≤ 2 := by
  rcases n with ⟨a | a, b | b⟩ <;> simp only [two, inTwo] <;> (try split_ifs) <;> simp [le_length]
theorem both_short (n : Labels G) : (both n).1.length ≤ 2 ∧ (both n).2.length ≤ 2 := by
  rcases n with ⟨a | a, b | b⟩ <;> simp only [both, inParts] <;> (try split_ifs) <;> simp [le_length]
theorem two_inj {n n' : Labels G} (h : (inTwo n).isSome) (h' : (inTwo n').isSome) (e₁ : (two n).1 = (two n').1) (e₂ : (two n).2 = (two n').2) : n = n' := by
  rcases n with ⟨a | a, b | b⟩ <;> rcases n' with ⟨a' | a', b' | b'⟩ <;> simp only [two, inTwo] at * <;> first | (cases h; done) | (cases h'; done) | skip
  by_cases c : a < 2 ^ 16 ∧ b < 2 ^ 16; swap; · rw [if_neg c] at h; cases h
  by_cases c' : a' < 2 ^ 16 ∧ b' < 2 ^ 16; swap; · rw [if_neg c'] at h'; cases h'
  rw [if_pos c, if_pos c'] at e₁ e₂
  rw [le_inj (n := 2) c.1 c'.1 e₁, le_inj (n := 2) c.2 c'.2 e₂]
theorem both_inj {n n' : Labels G} (h : (inParts n).isSome) (h' : (inParts n').isSome) (e₁ : (both n).1 = (both n').1) (e₂ : (both n).2 = (both n').2) : n = n' := by
  rcases n with ⟨a | a, b | b⟩ <;> rcases n' with ⟨a' | a', b' | b'⟩ <;> simp only [both, inParts] at * <;> first | (cases h; done) | (cases h'; done) | skip
  by_cases c : a < 256 ∧ b < 256 <;> by_cases c' : a' < 256 ∧ b' < 256 <;> simp only [c, c', if_true, if_false, and_self] at h h' e₁ e₂
  · rw [le_inj (n := 1) c.1 c'.1 e₁, le_inj (n := 1) c.2 c'.2 e₂]
  · split_ifs at h' e₁; exacts [by simpa [le_length] using congrArg List.length e₁, nomatch h']
  · split_ifs at h e₁; exacts [by simpa [le_length] using congrArg List.length e₁, nomatch h]
  · split_ifs at h h' e₁ e₂ with d d' <;> first | (cases h; done) | (cases h'; done) | skip
    have u := le_inj (n := 2) (by omega) (by omega) e₁; have v := le_inj (n := 2) (by omega) (by omega) e₂
    rw [show a = a' by omega, show b = b' by omega]
theorem Placed.two {n : Labels G} (h : Placed n) : (inTwo n).isSome := by
  obtain ⟨a, b, rfl, u, v⟩ := h; simp only [inTwo]; rw [if_pos ⟨by omega, by omega⟩]; rfl

/-! ## Tasks and committees -/
variable {T : Site} {w : Pinned G}
theorem xor_left {a b c : Fin 256} (e : a ^^^ c = b ^^^ c) : a = b := by
  have v (x : Fin 256) : (x ^^^ c).val = x.val ^^^ c.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.2 c.2)
  have := congrArg Fin.val e
  rw [v, v] at this
  exact Fin.ext (by simpa [Nat.xor_assoc] using congrArg (· ^^^ c.val) this)
theorem oneCommittee : OneCommittee := fun G pk y ρ ρ' hG inj h h' => by
  have N : #(G.members ρ') = #(G.members ρ) := by have := h.2.1; have := h'.2.1; omega
  have most {ρ} (h : Lists pk y ρ) : #(G.members ρ) < 2 * #((G.members ρ \ G.corrupt).image G.point) ∧ (G.members ρ \ G.corrupt).image G.point ⊆ Icc 1 #(G.members ρ) := by
    obtain ⟨m, f, g⟩ := hG.2 ρ
    have g := g.resolve_left h.1.ne_empty
    have := card_sdiff_add_card_inter (G.members ρ) G.corrupt
    refine ⟨by rw [card_image_of_injOn (m.injOn.mono (coe_subset.2 sdiff_subset))]; unfold Setup.f at f; omega, fun p u => ?_⟩
    obtain ⟨j, v, rfl⟩ := mem_image.1 u
    have l := h.2.2.2.1 j (mem_sdiff.1 v).1; have := h.2.1; have := (hG.1 j).1
    rw [keyAt, List.length_take, List.length_drop] at l
    exact mem_Icc.2 ⟨this, by omega⟩
  obtain ⟨a, b⟩ := most h; obtain ⟨a', b'⟩ := most h'
  rw [N] at a' b'
  have u := card_le_card (union_subset b b'); have v := card_union_add_card_inter ((G.members ρ \ G.corrupt).image G.point) ((G.members ρ' \ G.corrupt).image G.point)
  rw [Nat.card_Icc] at u
  obtain ⟨p, m⟩ : (((G.members ρ \ G.corrupt).image G.point) ∩ ((G.members ρ' \ G.corrupt).image G.point)).Nonempty := card_pos.1 (by omega)
  obtain ⟨j, m₁, e₁⟩ := mem_image.1 (mem_inter.1 m).1; obtain ⟨j', m₂, e₂⟩ := mem_image.1 (mem_inter.1 m).2
  have k : keyAt y j = keyAt y j' := by rw [keyAt, keyAt, e₁, e₂]
  cases inj (mem_sdiff.1 m₁).2 (mem_sdiff.1 m₂).2 ((h.2.2.2.2 j m₁).symm.trans (k.trans (h'.2.2.2.2 j' m₂)))
  exact (mem_filter.1 (mem_sdiff.1 m₁).1).2.symm.trans (mem_filter.1 (mem_sdiff.1 m₂).1).2
theorem lists_short (hG : G.Ok) {pk : Party G → Bytes} {y ρ} (h : Lists pk y ρ) : y.length < 2 ^ 64 := by
  have := card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => by simpa using hG.1 j) (hG.2 ρ).1.injOn
  rw [Nat.card_Icc] at this; have := h.2.1; omega
variable (T) in
/-- The first bytes of names of one committee come from a mask. -/
def Level (top : Made → Bytes) : Prop := ∃ ν : Bytes → Mask, ∀ cx ρ, top ⟨cx, 0, ρ, ρ⟩ = T.top (ν cx) ⟨cx, 0, ρ, ρ⟩
variable {top top' : Made → Bytes}
theorem Tells.eq (hT : T.Codes G) (l : Level T top) {y ρ ρ'} (h : Tells (G := G) top y ρ) (h' : Tells (G := G) top y ρ') : ρ = ρ' := by
  obtain ⟨ν, l⟩ := l
  have e := h.2.2.trans h'.2.2.symm
  rw [l, l] at e
  exact hT h.2.1 h'.2.1 (xor_left (List.cons.inj e).1)
theorem names_congr {t : Task G} {parts} (a : ∀ ρ, top ⟨(parts.getD 3 []).drop 2, 0, ρ, ρ⟩ = top' ⟨(parts.getD 3 []).drop 2, 0, ρ, ρ⟩)
    (b : ∀ ρ, top ⟨(parts.getD 6 []).drop 2, 0, ρ, ρ⟩ = top' ⟨(parts.getD 6 []).drop 2, 0, ρ, ρ⟩) : Names top t parts ↔ Names top' t parts := by
  simp only [Names, Tells, a, b]
def kindIn (parts : List Bytes) : ℕ := ((parts.getD 1 []).headD 0).val
theorem shape_sort {parts : List Bytes} {ρ ρ' t name} (h : shape (G := G) parts ρ ρ' = some (t, name)) : t.parties ⊆ G.members ρ ∧
    (kindIn parts = 3 ∧ (∃ S key, t = .reshare S key ρ') ∨ kindIn parts ≠ 3 ∧ t.receivers = ∅) := by
  rcases parts with _ | ⟨a, _ | ⟨_ | ⟨kind, _ | _⟩, _ | ⟨_ | ⟨K, _ | _⟩, _ | ⟨c, _ | ⟨l, _ | ⟨nm, more⟩⟩⟩⟩⟩⟩ <;> try cases h
  simp only [shape] at h
  have k : kindIn (a :: [kind] :: [K] :: c :: l :: nm :: more) = kind.val := rfl
  replace h := (Option.ite_none_right_eq_some.1 h).2
  split at h <;> (try split at h) <;> cases h
  all_goals first
    | exact ⟨Subset.rfl, .inr ⟨by rw [k]; omega, rfl⟩⟩
    | exact ⟨filter_subset .., .inr ⟨by rw [k]; omega, rfl⟩⟩
    | exact ⟨filter_subset .., .inl ⟨k.trans ‹_›, _, _, rfl⟩⟩
theorem shape_same {parts : List Bytes} (h : kindIn parts ≠ 3) (ρ ρ₁ ρ₂) : shape (G := G) parts ρ ρ₁ = shape parts ρ ρ₂ := by
  rcases parts with _ | ⟨a, _ | ⟨_ | ⟨kind, _ | _⟩, _ | ⟨_ | ⟨K, _ | _⟩, _ | ⟨c, _ | ⟨l, _ | ⟨name, more⟩⟩⟩⟩⟩⟩ <;> try rfl
  have h : kind.val ≠ 3 := h
  simp only [shape]
  generalize kind.val = n at h ⊢
  congr 1
  split <;> first | rfl | exact absurd rfl h | (split <;> simp_all)
theorem shape_cases {parts : List Bytes} {ρ ρ' t name} (h : shape (G := G) parts ρ ρ' = some (t, name)) : t.parties ⊆ G.members ρ ∧
    ((∃ S key, t = .reshare S key ρ') ∧ (∀ ρ₁ t₁ n₁, shape (G := G) parts ρ ρ₁ = some (t₁, n₁) → ∃ S key, t₁ = .reshare S key ρ₁) ∨
      t.receivers = ∅ ∧ ∀ ρ₁, shape (G := G) parts ρ ρ₁ = some (t, name)) :=
  (shape_sort h).imp_right (Or.imp (fun u => ⟨u.2, fun _ _ _ v => ((shape_sort v).2.resolve_right fun x => x.1 u.1).2⟩) fun u => ⟨u.2, fun _ => (shape_same u.1 ..).trans h⟩)
theorem Names.eq (hT : T.Codes G) (l : Level T top) {t t' : Task G} {parts} (h : Names top t parts) (h' : Names top t' parts) : t = t' := by
  obtain ⟨-, -, s, c₁, c₂⟩ := h; obtain ⟨-, -, s', c₁', c₂'⟩ := h'
  obtain ⟨⟨_, name⟩, s, rfl⟩ := Option.map_eq_some_iff.1 s; obtain ⟨⟨_, name'⟩, s', rfl⟩ := Option.map_eq_some_iff.1 s'
  dsimp only at *
  rw [← c₁.eq hT l c₁'] at s'
  obtain ⟨-, ⟨⟨S, key, u⟩, v⟩ | ⟨-, v⟩⟩ := shape_cases s
  · obtain ⟨S', key', u'⟩ := v _ _ _ s'
    rw [← (c₂ (by rw [u])).1.eq hT l (c₂' (by rw [u'])).1] at s'
    exact (Prod.mk.inj (Option.some.inj (s.symm.trans s'))).1
  · exact (Prod.mk.inj (Option.some.inj ((v _).symm.trans s'))).1
theorem number_inj (hG : G.Ok) {ρ ρ'} {a b : Party G} (ha : a ∈ G.members ρ ∪ G.members ρ') (hb : b ∈ G.members ρ ∪ G.members ρ')
    (e : number (G.members ρ') a = number (G.members ρ') b) : a = b := by
  have := hG.1 a; have := hG.1 b
  unfold number at e
  split_ifs at e with u v v
  · exact (hG.2 ρ').1.injOn u v (by omega)
  · omega
  · omega
  · exact (hG.2 ρ).1.injOn ((mem_union.1 ha).resolve_right u) ((mem_union.1 hb).resolve_right v) (by omega)
theorem Names.number (hG : G.Ok) {t : Task G} {parts} (h : Names top t parts) {a b} (ha : a ∈ everyone t) (hb : b ∈ everyone t)
    (e : number t.receivers a = number t.receivers b) : a = b := by
  obtain ⟨⟨_, name⟩, s, rfl⟩ := Option.map_eq_some_iff.1 h.2.2.1
  obtain ⟨sub, ⟨⟨S, key, u⟩, -⟩ | ⟨u, -⟩⟩ := shape_cases s
  · dsimp only at *
    have r : Task.receivers _ = _ := congrArg Task.receivers u
    rw [everyone, r] at ha hb; rw [r] at e
    exact number_inj hG (union_subset_union sub Subset.rfl ha) (union_subset_union sub Subset.rfl hb) e
  · dsimp only at *
    rw [everyone, u, union_empty] at ha hb; rw [u] at e
    exact (hG.2 _).1.injOn (sub ha) (sub hb) (by simpa [ChosenMoves.number] using e)
theorem number_lt (hG : G.Ok) (R) (a : Party G) : number R a < 256 ^ 2 := by have := hG.1 a; unfold number; split_ifs <;> omega
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
