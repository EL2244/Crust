import MoulinCores.Witness.Engine.Supply.Values
import MoulinCores.Statement.Engine.Specified
import SeedEngine.Setup.Witness.Served
import SeedEngine.Specified.Proof.ClockTools

/-! # A supply in the form with Keccak, for a frame with small sizes

The first coin has one key, and a seed has three keys under a name, for sources, masks and blinds. Each key has pages of 1,088 bytes, and each entry
has its strings at positions of its own. Pads are read in turn. Time shows the refused strings of seeds, pads and pads of Verdict. Other steps have a label for layer keys, one for each release and one more.

The lengths are far above the design, so this supply meets the premises but cannot be run. A seed has `3 · 2^40` pages under each name (over `2^51` bytes), a release
`2^40` pages, a pad over `2^45` bytes and an answer of the chain `2^22` pages. A party reads all pages of its seeds at each step, over `2^61` at 17 of 25. -/
noncomputable section
namespace MoulinCores.Run.Bytewise
open Common Finset Function Classical SeedEngine SeedEngine.Setting Run.Frame
open SeedEngine.Specified (Hashing Streaming Intake Form Reach leak)
open SeedEngine.Specified.Witness.Size (Coded decode)
open SeedEngine.Keyed (Parts)
open GyreHelped.Links (Key)
variable {p : Profile} (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f)

/-- The pages under `k` keys of long streams, the pages of a first coin, 32 bytes, and the bytes of a pad. -/
abbrev Long (k : ℕ) := Fin k → Fin (2 ^ 40) → Page
@[inherit_doc Long] abbrev Coin := Fin 1 → Fin (2 ^ 22) → Page
@[inherit_doc Long] abbrev Word := Fin 32 → Fin 256
@[inherit_doc Long] abbrev Room := Fin (33 * (2 * 2 ^ 39 + 64)) → Fin 256
/-- The labels of other steps. -/
inductive Step (D : Type) | layer | release (d : D) | other
instance {D : Type} [Fintype D] : Fintype (Step D) := Fintype.ofEquiv _ (proxy_equiv% Step D)

/-- How values are read. -/
structure Readers where
  (tail : Coin ≃ F.Tail) (mac : Word ≃ F.Mac)
  seed : Long 3 → Seeded F C C'
  refused : Long 3 → Set (ℕ × ℕ)
  (msg : Coded (fun a => (rule a).m) (F.setting C C').Msg) (ver : Coded (fun a => (rule a).m) (F.setting C C').Ver)
variable {F C C'} (R : Readers F C C')
namespace Readers
/-- The hash. A salt hashes the name of the key, the name of the set-up and the party beside 64 fresh bytes. -/
@[reducible] def hashing : Hashing (F.setting C C') where
  Page := Page
  No := Fin (2 ^ 128)
  first := ⟨1, fun _ => 2 ^ 22, fun _ => Fin.castLEEmb (by norm_num)⟩
  join := R.tail
  Fresh := Fin 64 → Fin 256
  Beside := F.Dg × F.Dg × p.Party
/-- Labels with `k` keys of pages. -/
@[reducible] def paged (k : ℕ) : Reach (Fin (2 ^ 128)) := ⟨k, fun _ => 2 ^ 40, fun _ => Fin.castLEEmb (by norm_num)⟩
@[reducible] def keys : (F.setting C C').Use ⊕ Step F.Dg → ℕ | .inl (.seed ..) => 3 | .inr (.release _) => 1 | _ => 0
@[reducible] def Plain : (F.setting C C').Use ⊕ Step F.Dg → Type
  | .inl (.seed ..) | .inl (.cover ..) | .inr (.release _) => Unit | .inl (.pad ..) | .inl (.verdict ..) => Room | _ => Word
/-- The bytes of a label with no pages. -/
def bytes {n : ℕ} : Long 0 × (Fin n → Fin 256) ≃ (Fin 1 → Fin n → Fin 256) := (Equiv.uniqueProd _ _).trans (Equiv.funUnique _ _).symm
/-- Reads a value in turn, or takes zero. -/
def inTurn {V : Type} [Zero V] (c : Coded (fun a => (rule a).m) V) (t : Long 0 × Room) : V := (along c bytes).read (decode rule c (n := 1) 0 []) (0, t)
/-- The streams under keys of 32 bytes. -/
@[reducible] def streaming [IsEmpty F.Bundle] : Streaming R.hashing where
  Key := Key
  Other := Step F.Dg
  reach l := paged (keys l)
  Plain := Plain
  plain | .inl (.seed ..) | .inl (.join ..) | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) | .inr .layer | .inr (.release _) | .inr .other => inferInstance
  plain' | .inl (.seed ..) | .inl (.join ..) | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) | .inr .layer | .inr (.release _) | .inr .other => inferInstance
  read _
    | .seed .. => fun t => R.seed t.1
    | .join .. => fun t => R.mac t.2
    | .pad .. => inTurn R.msg
    | .verdict .. => inTurn R.ver
    | .cover .. => fun _ b => isEmptyElim b
  seeds
    | .seed n U, _ => ⟨n, U, rfl⟩
    | .join .., h | .pad .., h | .verdict .., h | .cover .., h => absurd rfl h
  Shown := Set (ℕ × ℕ) ⊕ (Fin 1 → List Bool) ⊕ Unit
  shown _
    | .seed .. => fun t => .inl (R.refused t.1)
    | .pad .. => fun t => .inr (.inl ((along R.msg bytes).refused t))
    | .verdict .. => fun t => .inr (.inl ((along R.ver bytes).refused t))
    | .join .. | .cover .. => fun _ => .inr (.inr ())
variable [IsEmpty F.Bundle]

theorem near_any {A V : Type} {a a' : Fintype A} {b b' : Nonempty A} {c c' : Fintype V} {d d' : Nonempty V} {f : A → V} {δ : ℝ}
    (h : statDist ((@unif A a b).map f) (@unif V c d) ≤ δ) : statDist ((@unif A a' b').map f) (@unif V c' d') ≤ δ := by
  cases Subsingleton.elim a a'
  cases Subsingleton.elim c c'
  exact h
theorem first_even {A B V : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (f : A → V) : (unif (A × B)).map (fun t => f t.1) = (unif A).map f :=
  ext_mean fun _ => by simp [mean_unif_prod]
theorem second_even {A B V : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (f : B → V) : (unif (A × B)).map (fun t => f t.2) = (unif B).map f :=
  ext_mean fun _ => by simp [mean_unif_prod]
set_option exponentiation.threshold 500 in
theorem reads (seed : statDist ((unif _).map R.seed) (unif _) ≤ 1 / 2 ^ 257) (msg : Fintype.card R.msg.ι ≤ 2 ^ 39) (ver : Fintype.card R.ver.ι ≤ 2 ^ 39)
    (X : (F.setting C C').Profile) : R.streaming.long.Reads X (1 / 2 ^ 257) 1 := by
  refine ⟨by positivity, fun x y _ u => ?_, .inl rfl⟩
  cases u with
  | seed n U => exact near_any ((first_even (B := Unit) R.seed).symm ▸ seed)
  | join n j v => exact near_any ((statDist_eq_zero.2 ((second_even (A := Long 0) R.mac).trans (unif_map_equiv R.mac))).trans_le (by positivity))
  | pad r g a => exact near_any ((along_near R.msg bytes msg le_rfl 0).trans (by norm_num))
  | verdict g v a => exact near_any ((along_near R.ver bytes ver le_rfl 0).trans (by norm_num))
  | cover r g B =>
    refine (statDist_eq_zero.2 ?_).trans_le (by positivity)
    have : Unique (Use.Ans (F.setting C C') (.cover r g B)) := Pi.uniqueOfIsEmpty _
    have k (μ : PMF (Use.Ans (F.setting C C') (.cover r g B))) : μ = .pure default := by
      rw [← μ.bind_pure, show (PMF.pure : _ → PMF _) = fun _ => PMF.pure default from funext fun a => congrArg _ (Subsingleton.elim ..), PMF.bind_const]
    exact (k _).trans (k _).symm
theorem leak_any {A V W : Type} {a a' : Fintype A} {b b' : Nonempty A} {c c' : Fintype V} {d d' : Nonempty V} {f : A → V} {g : A → W} {δ : ℝ}
    (h : @leak A V W a b c d f g ≤ δ) : @leak A V W a' b' c' d' f g ≤ δ := by
  cases Subsingleton.elim a a'
  cases Subsingleton.elim c c'
  exact h
set_option exponentiation.threshold 500 in
theorem timed {X : (F.setting C C').Profile} (r : R.streaming.long.Reads X (1 / 2 ^ 257) 1) (seed : leak R.seed R.refused ≤ 1 / 2 ^ 257)
    (msg : Fintype.card R.msg.ι ≤ 2 ^ 39) (ver : Fintype.card R.ver.ι ≤ 2 ^ 39) : R.streaming.Timed X (1 / 2 ^ 257) 1 := by
  refine ⟨fun x y hx u => ?_, .inl rfl⟩
  cases u with
  | seed n U => exact leak_any ((Specified.Proof.coded _ _ _ R.streaming.Shown _ _ .inl).trans ((Specified.Proof.Strings.leak_comp (φ := fun t : Long 3 × Unit => t.1)
      ((first_even id).trans (PMF.map_id _)) R.seed R.refused).trans_le seed))
  | join n j v => exact (Specified.Proof.leak_const _ _).trans (r.near x y hx _)
  | pad k g a => exact leak_any ((Specified.Proof.coded _ _ _ R.streaming.Shown _ _ fun w => .inr (.inl w)).trans
      ((along_timed R.msg bytes msg le_rfl 0).trans (by norm_num)))
  | verdict g v a => exact leak_any ((Specified.Proof.coded _ _ _ R.streaming.Shown _ _ fun w => .inr (.inl w)).trans
      ((along_timed R.ver bytes ver le_rfl 0).trans (by norm_num)))
  | cover k g B => exact (Specified.Proof.leak_const _ _).trans (r.near x y hx _)
theorem most (l) : (R.streaming.reach l).keys ≤ 3 := by rcases l with (_ | _ | _ | _ | _) | (_ | _ | _) <;> simp [keys]

/-! ## Labels by use -/
/-- The number of parts of a label, and the answer at a part: a key of pages, or the bytes of the label. -/
@[reducible] def uses : R.streaming.short.Label → ℕ | .inl (.seed ..) => 3 | _ => 1
@[reducible, inherit_doc uses] def Part : R.streaming.short.Label → Type | .inl (.seed ..) => F.Dg | l => R.streaming.short.Ans l
theorem uses_le (l) : R.uses l ≤ 3 := by rcases l with (_ | _ | _ | _ | _) | _ <;> simp
instance partFin : (l : R.streaming.short.Label) → Fintype (R.Part l)
  | .inl (.seed ..) => F.dg | .inl (.join ..) | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) | .inr _ => Keying.fin _ _
instance partSome : (l : R.streaming.short.Label) → Nonempty (R.Part l)
  | .inl (.seed ..) => F.dg' | .inl (.join ..) | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) | .inr _ => Keying.some _ _
variable (P : Setup.Setting)
/-- The parts of all labels under all names of set-ups. -/
@[reducible] def split : Parts (P.Dg × R.streaming.short.Label) fun z => R.streaming.short.Ans z.2 where
  B := (P.Dg × R.streaming.short.Label) × Fin 3
  Z b := R.Part b.1.2
  count z := R.uses z.2
  part z i := (z, i.castLE (R.uses_le _))
  apart := by
    rintro ⟨z, i⟩ ⟨z', i'⟩ h
    obtain ⟨rfl, k⟩ := Prod.mk.inj h
    exact congrArg _ (Fin.castLE_injective _ k)
  join
    | (_, .inl (.seed ..)) => (Equiv.prodUnique _ _).symm
    | (_, .inl (.join ..)) | (_, .inl (.pad ..)) | (_, .inl (.verdict ..)) | (_, .inl (.cover ..)) | (_, .inr _) => Equiv.funUnique (Fin 1) _
/-- The form with Keccak, for any function on parts. -/
def form (F₀ : Key → (b : (R.split P).B) → (R.split P).Z b) : Form R.streaming P where
  π := R.split P
  Y₀ := (R.split P).Z
  F₀ := F₀
  gen _ := id
  long _ := False
  Blk := Unit
  κ := Unit
  enc _ := 1
  counter := ⟨fun l => l.2.elim, fun l => l.2.elim, fun l => l.2.elim⟩
  parts := 3
  blocks := 0
  seeds _ _ := False.elim
  count _ := R.uses_le _
  len l := l.2.elim
  plain _ _ := PMF.map_id _
  cipher l := l.2.elim
end Readers

/-- The key of each entry of a seed: sources, masks or blinds. -/
def home {V₀ V₁ V₂ : Type} (c₀ : Code V₀) (c₁ : Code V₁) (c₂ : Code V₂) : (c₀.prod (c₁.prod c₂)).C.ι → Fin 3 := Sum.elim 0 (Sum.elim 1 2)
/-- A seed gives its sources, masks and blinds by spare strings, each from the pages under its own key, and `refused` gives all strings that do not fit. -/
def BySpares (read : Long 3 → Seeded F C C') (refused : Long 3 → Set (ℕ × ℕ)) : Prop := ∃ (c₀ : Code (Drawn F)) (c₁ : Code (Masks F C C')) (c₂ : Code (Blinds F C C')),
  Shows ((c₀.prod (c₁.prod c₂)).via (regroup C C')) (home c₀ c₁ c₂) read refused
set_option exponentiation.threshold 500 in
theorem exists_readers (h : Narrow F) (tail : Coin ≃ F.Tail) (mac : Word ≃ F.Mac) : ∃ R : Readers F C C', R.tail = tail ∧ BySpares R.seed R.refused ∧
    statDist ((unif _).map R.seed) (unif _) ≤ 1 / 2 ^ 257 ∧ leak R.seed R.refused ≤ 1 / 2 ^ 257 ∧ Fintype.card R.msg.ι ≤ 2 ^ 39 ∧ Fintype.card R.ver.ι ≤ 2 ^ 39 := by
  obtain ⟨c₀, a⟩ := h.drawn'
  obtain ⟨c₁, b⟩ := h.masks C C'
  obtain ⟨c₂, c⟩ := h.blinds C C'
  obtain ⟨seed, refused, s, near, time⟩ := exists_shows ((c₀.prod (c₁.prod c₂)).via (regroup C C')) (n := 2 ^ 40) (a.prod (b.prod c)) (by norm_num) (home c₀ c₁ c₂)
  obtain ⟨msg, m, -⟩ := (h.message C C').exact
  obtain ⟨ver, v, -⟩ := (h.verdict C C').exact
  exact ⟨⟨tail, mac, seed, refused, msg, ver⟩, rfl, ⟨c₀, c₁, c₂, s⟩, near.trans (by norm_num), time.trans (by norm_num), m, v⟩

end MoulinCores.Run.Bytewise
