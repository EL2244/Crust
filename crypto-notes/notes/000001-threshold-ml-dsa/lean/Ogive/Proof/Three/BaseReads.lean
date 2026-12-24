import Ogive.Proof.Three.BaseOnly
/-! # The points that each piece of honest code calls -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α γ : Type} {U : Ora .three Γ → Prop}

abbrev pt (x : Point .three Γ) : Ora .three Γ := .inr (.inl x)
abbrev ky (x : Keyed Γ) : Ora .three Γ := .inr (.inr x)
/-- U holds at the key of the group and at its stream for the use x, under any key. -/
def Streams (U : Ora .three Γ → Prop) (pid : Hash) (S : Seats Γ) (g : Fin 3) (x : Use Γ) : Prop :=
  U (ky (.pool (S.group g) pid)) ∧ ∀ k, U (pt (.stream k pid (S.group g) x))
theorem only_fips {y : Bytes} (h : U (.inl y)) : Only U (fips y) := only_call h
theorem only_H {x : Point .three Γ} (h : U (pt x)) : Only U (H x) := only_call h
theorem only_F {x : Keyed Γ} (h : U (ky x)) : Only U (F x : Three.Code Γ _) := only_call h
theorem only_answer {z : Ora .three Γ} (h : U z) : Only U z.answer := by
  rcases z with y | x | x
  exacts [only_fips h, only_H h, only_ite (fun _ => only_map _ (only_F h)) fun _ => trivial]
theorem only_digest (h : ∀ y, U (.inl y)) (pk m) : Only U (digest fips pk m) := only_bind (only_fips (h _)) fun _ => only_bind (only_fips (h _)) fun _ => trivial
theorem only_accepts (h : ∀ y, U (.inl y)) (ω pk m s) : Only U (accepts fips ω pk m s) :=
  only_bind (only_bind (only_bind (only_digest h _ _) fun _ => only_bind (only_fips (h _)) fun _ => trivial) fun _ =>
    only_bind (only_fips (h _)) fun _ => trivial) fun _ => trivial
theorem only_steer (h : ∀ y, U (.inl y)) (ρ : Row) (f A t mu w y) : Only U (ρ.steer f fips A t mu w y) :=
  only_bind (only_each fun _ => only_fips (h _)) fun _ => only_bind (only_each fun _ => only_map _ (only_fips (h _))) fun _ => trivial
theorem only_own [Zero α] {p : Fin 3} {x : Fin 3 → Three.Code Γ α} (h : ∀ g, g ≠ p + 1 → Only U (x g)) : Only U (own p x) :=
  only_each fun g => only_ite (fun _ => trivial) (h g)
theorem only_staged [Zero α] {l : List γ} {x : Fin 64 → γ → Three.Code Γ α} (h : ∀ k, ∀ y ∈ l, Only U (x k y)) : Only U (staged l x) :=
  only_each fun k => only_elim trivial fun y e => h k y (List.mem_of_getElem? e)
section
variable {A : Mat} {pid d₁ toss : Hash} {S : Seats Γ} {g : Fin 3} {j : ℕ}
theorem only_stream {x : Use Γ} (h : Streams U pid S g x) : Only U (stream pid S g x) := only_bind (only_F h.1) fun _ => only_H (h.2 _)
theorem only_nonce (h : Streams U pid S g (.nonce toss j)) : Only U (nonce A pid S toss j g) := only_map _ (only_stream h)
theorem only_drawn (h : Streams U pid S g (.nonce toss j)) (h' : Streams U pid S g (.noise toss j)) : Only U (drawn A pid S toss j g).run := by
  refine only_optionBind (only_nonce h) fun _ => ?_
  simp only [if_true]
  exact only_optionBind (only_optionBind (only_stream h') fun _ => trivial) fun _ => trivial
theorem only_count {s} {x : Attempt} {c} (h : Streams U x.pid S g (.nonce x.toss x.j)) (h' : Streams U x.pid S g (.noise x.toss x.j)) : Only U (count A s S x c g) :=
  only_bind (only_nonce h) fun _ => only_bind (only_stream h') fun _ => trivial
theorem only_halfOf {l : Fin 3} (h : Streams U pid S g (.half d₁ (S l))) : Only U (halfOf pid S d₁ g l) := only_stream h
theorem only_halves (h : ∀ i, Streams U pid S g (.half d₁ i)) : Only U (halves pid S d₁ g) :=
  only_map _ (only_each fun _ => only_ite (fun _ => only_halfOf (h _)) fun _ => trivial)
theorem only_sdOf {i : Γ.Party} {a K : ℕ} (h : U (pt (.token pid a K i))) (h' : ∀ d, U (ky (.tag i d))) : Only U (sdOf i pid a K : Three.Code Γ _) :=
  only_bind (only_H h) fun _ => only_F (h' _)
theorem only_picks {Y : Type} {t} {l : Listed Y} {coin start n} (h : ∀ y, U (.inl y)) (h' : ∀ k, U (pt (.shift coin d₁ k))) :
    Only U (picks A t d₁ l coin start n) :=
  only_map _ (only_mapM fun _ _ => only_map _ (only_optionBind trivial fun _ => only_optionBind (only_H (h' _)) fun _ =>
    only_optionBind (only_steer h _ _ _ _ _ _ _) fun _ => trivial))
theorem only_sealOf {lb : Hash} (h : ∀ m, U (ky (.seal (S g) m lb))) : Only U (sealOf S g lb) :=
  only_bind (only_F (h _)) fun _ => only_bind (only_F (h _)) fun _ => trivial
theorem only_covered {lb : Hash} (h : ∀ l, U (ky (.seal l (S g) lb))) (h' : ∀ l, Streams U pid S l (.cover lb)) : Only U (covered pid S g lb) :=
  only_each fun _ => only_ite (fun _ => trivial) fun _ => only_bind (only_F (h _)) fun _ => only_bind (only_stream (h' _)) fun _ => trivial
variable {x : Named Γ} {n : ℕ}
theorem only_mask (h : Hidden S g → U (ky (.mask pid n g))) : Only U (mask pid S x n g) := only_ite (fun e => only_F (h e)) fun _ => trivial
theorem only_loose (h : Hidden S g → U (ky (.piece pid n g))) : Only U (loose pid S x n g) := only_ite (fun e => only_F (h e)) fun _ => trivial
theorem only_piece (h : g = last S → U (ky (.number pid n)) ∧ ∀ g, U (ky (.mask pid n g))) (h' : ∀ g, U (ky (.piece pid n g))) : Only U (piece pid S x n g) :=
  only_ite (fun e => only_bind (only_F (h e).1) fun _ => only_bind (only_each fun _ => only_mask fun _ => (h e).2 _) fun _ =>
    only_bind (only_loose fun _ => h' _) fun _ => only_bind (only_loose fun _ => h' _) fun _ => trivial) fun _ => only_loose fun _ => h' _
end
/-- U holds at all cells of kits of the pool. -/
def Kitted (U : Ora .three Γ → Prop) (pid : Hash) : Prop := ∀ n, U (ky (.number pid n)) ∧ ∀ g, U (ky (.mask pid n g)) ∧ U (ky (.piece pid n g))
section
variable {A : Mat} {β : Books Γ} {i : Γ.Party} {P : Pool Γ} {pid d₁ d₂ d lb : Hash} {r : Γ.Party → Pair} {x₀ : Option Pair} {kit : ℕ}
  {places : List (ℕ × Attempt × Pick)} {st : Stage Γ} {g : Fin 3}
theorem only_pieces (h : Kitted U pid) : Only U (pieces pid P st) :=
  only_own fun _ _ => only_staged fun _ _ _ => only_piece (fun _ => ⟨(h _).1, fun g => ((h _).2 g).1⟩) fun g => ((h _).2 g).2
theorem only_veils (h : ∀ a b, Streams U pid P.S g (.veil d₂ a b)) : Only U (veils pid P d₂ places kit g) := only_staged fun _ _ _ => only_stream (h _ _)
theorem only_gated {a K : ℕ} {ct : Hash} (h : U (pt (.token pid a K i))) (h' : ∀ d, U (ky (.tag i d))) (hg : ∀ l m, U (ky (.gate l m ct))) :
    Only U (gated i P pid a K ct) :=
  only_bind (only_each fun _ => only_ite (fun _ => trivial) fun _ => only_F (hg _ _)) fun _ => only_bind (only_sdOf h h') fun _ =>
    only_bind (only_each fun _ => only_ite (fun _ => trivial) fun _ => only_F (hg _ _)) fun _ => trivial
theorem only_naming {pk} {q : Ask .three Γ} {l} (h : ∀ y, U (.inl y)) (h' : ∀ mu l, U (pt (.list q.pid q.S q.approvers q.w mu l))) : Only U (naming pk q l) :=
  only_bind (only_digest h _ _) fun _ => only_bind (only_H (h' _ _)) fun _ => trivial
theorem only_begin {y rq} (h : ∀ c, U (pt (.opened d₁ c))) : Only U (begin d₁ y rq) := by
  cases rq; exacts [only_map _ (only_H (h _)), trivial, trivial]
/-- The draws of the group g for all attempts of a stage. -/
def Draws' (U : Ora .three Γ → Prop) (S : Seats Γ) (places : List (ℕ × Attempt × Pick)) (g : Fin 3) : Prop :=
  ∀ y ∈ places, Streams U y.2.1.pid S g (.nonce y.2.1.toss y.2.1.j) ∧ Streams U y.2.1.pid S g (.noise y.2.1.toss y.2.1.j)
theorem only_counts (h : Hidden P.S P.p → ∀ n, U (ky (.mask pid n P.p))) (h' : ∀ g, ¬ Hidden P.S g → Draws' U P.S places g) : Only U (counts A P pid r kit places) :=
  only_each fun g => only_ite (fun e => only_ite (fun e' => only_staged fun _ _ _ => only_F (by subst e'; exact h e _)) fun _ => trivial)
    fun e => only_staged fun _ y hy => only_bind (only_count (h' g e y hy).1 (h' g e y hy).2) fun _ => trivial
theorem only_realO (h : Hidden P.S g → ∀ n, U (ky (.mask pid n g))) (h' : Draws' U P.S places g) : Only U (realO A P pid r x₀ kit places g) :=
  only_staged fun _ y hy => only_bind (only_mask fun e => h e _) fun _ => only_bind (only_count (h' y hy).1 (h' y hy).2) fun _ => trivial
theorem only_toldOf {told c n} (h : Kitted U pid) : Only U (toldOf P pid st told c n) := only_bind (only_pieces h) fun _ => trivial
theorem only_lastKeys {keys} (h : ∀ m, U (ky (.seal Γ.u m lb))) : Only U (lastKeys β P d₁ lb keys) :=
  only_each fun _ => only_ite (fun e => only_map _ (only_sealOf (by rw [e]; exact h))) fun _ => trivial
theorem only_seals (h : ∀ l, U (ky (.seal l Γ.u lb))) (h' : Γ.u ∈ univ.image P.S → ∀ q, P.S q ≠ Γ.u → Streams U pid P.S (q + 1) (.cover lb)) :
    Only U (seals β P pid d₁ lb) :=
  only_each fun q => only_map _ (only_ite (fun e => only_bind (only_stream (h' e.2 q e.1)) fun _ => only_bind (only_F (h _)) fun _ => trivial) fun _ => trivial)
end

/-! ## The place of u -/
theorem mem_group (S : Seats Γ) (g : Fin 3) (i : Γ.Party) : i ∈ S.group g ↔ S g = i ∨ S (g + 1) = i := by
  refine mem_image.trans ⟨fun ⟨p, h, e⟩ => ?_, fun h => h.elim (fun e => ⟨g, mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩, e⟩)
    fun e => ⟨g + 1, mem_filter.2 ⟨mem_univ _, Or.inr rfl⟩, e⟩⟩
  rcases (mem_filter.1 h).2 with rfl | rfl; exacts [.inl e, .inr e]
theorem hidden_iff (S : Seats Γ) (g : Fin 3) : Hidden S g ↔ S g ≠ Γ.u ∧ S (g + 1) ≠ Γ.u := by rw [Hidden, mem_group, not_or]
/-- The own groups of the place of u are known. -/
theorem known_own {S : Seats Γ} {q g : Fin 3} (h : S q = Γ.u) (e : g ≠ q + 1) : ¬ Hidden S g := by
  rw [hidden_iff]; rintro ⟨a, b⟩
  have : g = q ∨ g + 1 = q := (by decide : ∀ q g : Fin 3, g ≠ q + 1 → g = q ∨ g + 1 = q) q g e
  rcases this with rfl | rfl; exacts [a h, b h]
/-- In a seated set the group that u lacks is hidden, so the first hidden group is hidden. -/
theorem hidden_lacked {S : Seats Γ} (s : Seated .three S) {q : Fin 3} (h : S q = Γ.u) : Hidden S (q + 1) := by
  have inj : Injective S := StrictMono.injective s
  rw [hidden_iff, ← h]
  exact ⟨fun e => (by decide : ∀ q : Fin 3, q + 1 ≠ q) q (inj e), fun e => (by decide : ∀ q : Fin 3, q + 1 + 1 ≠ q) q (inj e)⟩
theorem hidden_last {S : Seats Γ} (s : Seated .three S) : Hidden S (last S) := by
  unfold last; split_ifs with a b
  exacts [a, b, by
    by_contra c
    have inj : Injective S := StrictMono.injective s
    simp only [hidden_iff, not_and_or, not_not] at a b c
    have (x y : Fin 3) (hx : S x = Γ.u) (hy : S y = Γ.u) : x = y := inj (hx.trans hy.symm)
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
      first | exact absurd (this _ _ a b) (by decide) | exact absurd (this _ _ a c) (by decide)]
theorem piece_known {S : Seats Γ} (s : Seated .three S) {g : Fin 3} (h : ¬ Hidden S g) (pid x n) : piece pid S x n g = pure (x.piece n g) := by
  rw [piece, if_neg fun e : g = last S => h (e ▸ hidden_last s), loose, if_neg h]
section
variable {β : Books Γ} {P : Pool Γ} {pid d₁ d₂ d : Hash} {st : Stage Γ}
/-- At the place of u the pieces are those that the adversary named, so no call is made. -/
theorem only_pieces_known (s : Seated .three P.S) {q : Fin 3} (h : P.S q = Γ.u) : Only U (pieces pid { P with p := q } st) :=
  only_own fun _ e => only_staged fun _ _ _ => by rw [piece_known s (known_own h e)]; trivial
theorem only_others {k T} (s : Seated .three P.S) (h : ∀ g, ¬ Hidden P.S g → Streams U pid P.S g (.stage d)) : Only U (others β P pid d₁ k d st T) :=
  only_each fun _ => only_ite (fun e => only_bind (only_pieces_known s e) fun _ =>
    only_bind (only_own fun g e' => only_stream (h g (known_own e e'))) fun _ => trivial) fun _ => trivial
theorem only_close {n first T} (s : Seated .three P.S) (h : ∀ d o n c p, U (pt (.claim d o n c p))) (h' : ∀ d n k c, U (pt (.stage d n k c)))
    (hs : ∀ d g, ¬ Hidden P.S g → Streams U pid P.S g (.stage d)) : Only U (close β P pid d₁ n d₂ st first T) :=
  only_bind (only_elim trivial fun _ _ => only_H (h _ _ _ _ _)) fun _ => only_bind (only_H (h' _ _ _ _)) fun d => only_bind (only_each fun _ =>
    only_ite (fun e => only_bind (only_pieces_known s e) fun _ => only_bind (only_own fun g e' => only_stream (hs d g (known_own e e'))) fun _ => trivial)
      fun _ => trivial) fun _ => trivial
end
end Ogive.Three.Proof
