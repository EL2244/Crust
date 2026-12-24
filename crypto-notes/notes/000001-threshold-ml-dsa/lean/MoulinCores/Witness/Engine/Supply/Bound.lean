import MoulinCores.Witness.Engine.Supply.Rows
import MoulinCores.Main

/-! # The bounds from the set-up on, in numbers -/
noncomputable section
namespace MoulinCores.Run.Bytewise
open Common Common.KeyOnly Finset Function Classical SeedEngine Run.Frame Frame.Supply
open SeedEngine.Specified (Dealing)
open SeedEngine.Setup.Setting (Hedging freshOpens freshSimulator wiredTerms unhedged)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} {X : F.Rules C C'} {z : Specified.Sizes} {u m : ℕ}

theorem ends_le (N : Counts) (a y : ℝ) {c : ℕ} {e : ℝ} (few : c ≤ 2 ^ 128) (he : e = c) : joinedBound p N a (e * bits 252) y ≤ joinedBound p N a (bits 124) y := by
  have : e * bits 252 ≤ bits 124 := by
    have : e ≤ 2 ^ 128 := he ▸ by exact_mod_cast few
    rw [Join.bits_ofNat 252, Join.bits_ofNat 124]
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  unfold joinedBound
  gcongr

/-- **Both claims apply together, second kind.** Where all premises are met and no cipher is used, an adversary within the caps forges with chance at most the terms
of solvers and finders, `2^-122`, the failures of a KEM and `joinedBound` with `2^-124` for messages. -/
theorem Met.second (met : Met K X z u m) (plain : K.form.blocks = 0) (rings : F.rings.Ok (bits 252)) {d : Chains} {N : Counts} (serve : d.Serve p N)
    (h h' n : ℕ) (a : ℝ) (few : h' + F.perMove * m ≤ 2 ^ 128) :
    let ends (A : Adversary p (Bytes × Sig)) := joinedBound p N a (bits 124) (endTerm C N A (h + 4 * m + 4 * (F.perMove * m)) (2 * (F.perMove * m)))
    (∀ (W : K.setup.Wiring) (D : Hedging W) (P : Opened → K.Player (K.Wired D) (Wired.Ans K D) (Bytes × Sig)), W.κ.failure ≤ bits 174 →
      Fintype.card D.Fresh = 2 ^ 512 → (∀ w, Calls (P w) h h' u m n (2 ^ 62) ∧ Sends (P w) (fun | .inl (.inl (.hash _)) => true | _ => false) (2 ^ 128) ∧
        Sends (P w) (fun | .inl (.inr _) => true | _ => false) (2 ^ 128)) → let G := playShown d.draw N (K.ports _ _) P
      K.onKem X D G ≤ wiredTerms (unhedged D (K.overKem X D G)) + K.kemTerms X n D G + bits 122 + Fintype.card K.setup.Id * bits 169 +
        ends (K.adversary X N (freshOpens D) (freshSimulator D) P)) ∧
    ∀ (D : Dealing K.setup) (P : Opened → K.Player D.Post Dealing.Post.Ans (Bytes × Sig)) (e : ℕ), Fintype.card D.Fresh = 2 ^ 512 → e ≤ 2 ^ 64 →
      (∀ w, Calls (P w) h h' u m n (2 ^ 62) ∧ Sends (P w) (Sum.elim Dealing.Post.deals fun _ => false) e ∧
        Sends (P w) (Sum.elim Dealing.Post.hashes fun _ => false) (2 ^ 128)) → let G := playShown d.draw N (K.ports _ _) P
      K.onDeal X D G ≤ K.dealTerms X n D G e + bits 122 + ends (K.adversary X N Dealing.Post.opens (Specified.dealtSimulator D) P) := by
  obtain ⟨x, y⟩ := Main.onSpecified p F C C' K X N d z h h' u m n (2 ^ 62) _ a serve met.joined met.ok rings
  obtain ⟨v, w⟩ := met.errors Main.errorsAtSize plain n
  exact ⟨fun W D P f g k => (x W D P _ _ k).1.trans (add_le_add (v W D _ _ _ f g le_rfl le_rfl) (ends_le N a _ few (by push_cast; rfl))),
    fun D P e f g k => (y D P _ _ k).1.trans (add_le_add (w D _ _ _ f g le_rfl) (ends_le N a _ few (by push_cast; rfl)))⟩

open First.Supplied in
/-- **The same for the first kind.** -/
theorem Met.first (met : Met K X z u m) (plain : K.form.blocks = 0) {panel : p.Crew → Finset p.Party} (tags : F.tagged ∧ ∀ c, panel c ⊆ F.preparers c)
    (rings : Wire.First.Ok F.rings panel (bits 252)) {d : Chains} {N : Counts} (serve : d.Serve p N) (h h' n : ℕ) (a : ℝ)
    (few : h' + 4 * (F.perMove * m) ≤ 2 ^ 128) :
    let ends (A : Adversary p (Bytes × Sig)) := joinedBound p N a (bits 124) (endTerm C N A (h + 4 * m + 4 * (F.perMove * m)) (F.perMove * m))
    (∀ (W : K.setup.Wiring) (D : Hedging W) (P : Opened → Caller K (K.Wired D) (Wired.Ans K D) (Bytes × Sig)), W.κ.failure ≤ bits 174 →
      Fintype.card D.Fresh = 2 ^ 512 → (∀ w, First.Supplied.Calls (P w) h h' u m n (2 ^ 62) ∧
        First.Supplied.Sends (P w) (fun | .inl (.inl (.hash _)) => true | _ => false) (2 ^ 128) ∧
        First.Supplied.Sends (P w) (fun | .inl (.inr _) => true | _ => false) (2 ^ 128)) → let G := First.play panel N d.draw (ports K _ _) opened P
      K.onKem X D G ≤ wiredTerms (unhedged D (K.overKem X D G)) + K.kemTerms X n D G + bits 122 + Fintype.card K.setup.Id * bits 169 +
        ends (forging panel K X N (freshOpens D) (freshSimulator D) P)) ∧
    ∀ (D : Dealing K.setup) (P : Opened → Caller K D.Post Dealing.Post.Ans (Bytes × Sig)) (e : ℕ), Fintype.card D.Fresh = 2 ^ 512 → e ≤ 2 ^ 64 →
      (∀ w, First.Supplied.Calls (P w) h h' u m n (2 ^ 62) ∧ First.Supplied.Sends (P w) (Sum.elim Dealing.Post.deals fun _ => false) e ∧
        First.Supplied.Sends (P w) (Sum.elim Dealing.Post.hashes fun _ => false) (2 ^ 128)) → let G := First.play panel N d.draw (ports K _ _) opened P
      K.onDeal X D G ≤ K.dealTerms X n D G e + bits 122 + ends (forging panel K X N Dealing.Post.opens (Specified.dealtSimulator D) P) := by
  obtain ⟨x, y⟩ := Main.onSpecifiedFirst p F panel C C' K X N d z h h' u m n (2 ^ 62) _ a serve ⟨met.joined, tags⟩ met.ok rings
  obtain ⟨v, w⟩ := met.errors Main.errorsAtSize plain n
  exact ⟨fun W D P f g k => (x W D P _ _ k).1.trans (add_le_add (v W D _ _ _ f g le_rfl le_rfl) (ends_le N a _ few (by push_cast; rfl))),
    fun D P e f g k => (y D P _ _ k).1.trans (add_le_add (w D _ _ _ f g le_rfl) (ends_le N a _ few (by push_cast; rfl)))⟩
/-- On both rows `2^127` calls of `Hash` and `2^113` moves meet the last cap, and the supply uses no cipher. -/
theorem caps_fit : 2 ^ 127 + second.perMove * 2 ^ 113 ≤ 2 ^ 128 ∧ 2 ^ 127 + 4 * (first.perMove * 2 ^ 113) ≤ 2 ^ 128 ∧
    ∀ (h : Narrow F) (R : Readers F C C') I n H F₀, (supply h R I n H F₀).form.blocks = 0 :=
  ⟨(by norm_num : 2 ^ 127 + (128 * (34 + 2) + 2) * 2 ^ 113 ≤ 2 ^ 128), (by norm_num : 2 ^ 127 + 4 * ((128 * (2 + 2) + 2) * 2 ^ 113) ≤ 2 ^ 128),
    fun _ _ _ _ _ _ => rfl⟩

end MoulinCores.Run.Bytewise
