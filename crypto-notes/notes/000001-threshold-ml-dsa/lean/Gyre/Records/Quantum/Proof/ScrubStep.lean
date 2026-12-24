import Gyre.Records.Quantum.Proof.ScrubDefs
/-! # One step of game 1 against one step of game 2

Game 2 hashes the statements of a move once more and drops each tag that no honest member has made. The second run of the hashes
gives the same digests and repeats entries of the list. A dropped tag is a guess at a value that the table lacks. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Scrub
open Common Gyre.Circuit Classical Function Prog
open Finset hiding val
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start Path lawWith_serve_eq)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted.Scrub (val val_seq val_le_one Close close_read close_guess close_each fills)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β γ : Type}

theorem ro_at {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {x : Z} {U : Tab V} {r} (h : r ∈ (ro ν x U).support) :
    r.2 x = some r.1 ∧ ∀ a, a ≠ x → r.2 a = U a := by
  rw [(mem_ro ν h).1]; exact ⟨update_self .., fun a ha => update_of_ne ha ..⟩
/-- Code that only hashes. -/
inductive Hashes : Code p π α → Prop
  | ret (a : α) : Hashes (pure a)
  | hash (h : Node p π) (k : Digest → Code p π α) : (∀ d, Hashes (k d)) → Hashes (hash h >>= k)
theorem Hashes.one (h : Node p π) : Hashes (Typed.hash h) := .hash h pure .ret
theorem Hashes.bind {c : Code p π α} {f : α → Code p π β} (h : Hashes c) (hf : ∀ a, Hashes (f a)) : Hashes (c >>= f) := by
  induction h with
  | ret a => exact hf a
  | hash h k _ ih => exact .hash h (fun d => k d >>= f) ih
theorem Hashes.each {n : ℕ} {f : Fin n → Code p π α} (h : ∀ i, Hashes (f i)) : Hashes (each n f) := by
  induction n with
  | zero => exact .ret _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .ret _

variable {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π}
/-- A run of hashes fills the table at digests alone, and a second run repeats it. -/
theorem Hashes.rerun {c : Code p π α} (hc : Hashes c) (bk : Book p.N π) (l : Log p π) (U : Known p π) :
    ∀ r ∈ (lawWith (ro law₂) (c.serve (hostL z ν inlaid m) (bk, l)) U).support, ∃ k, r.1.2 = (bk, k ++ l) ∧
      (∀ a, r.2 (.inr a) = U (.inr a)) ∧ ∀ l' (U' : Known p π), (∀ a v, r.2 a = some v → U' a = some v) →
        lawWith (ro law₂) (c.serve (hostL z ν inlaid m) (bk, l')) U' = PMF.pure ((r.1.1, bk, k ++ l'), U') := by
  induction hc generalizing l U with
  | ret a =>
    intro r hr
    rw [serve_pure, mem_lawWith_pure] at hr; subst hr
    exact ⟨[], rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  | hash h k _ ih =>
    have e (l : Log p π) : (Typed.hash h >>= k).serve (hostL z ν inlaid m) (bk, l) =
        call (R := Two Late.In.Out Side.Out) (.inl (.hash h)) >>= fun d => (k d).serve (hostL z ν inlaid m) (bk, (h, d) :: l) := rfl
    intro r hr
    rw [e] at hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call] at hy
    obtain ⟨k₀, e₁, e₂, e₃⟩ := ih y.1 _ _ r hr
    refine ⟨k₀ ++ [(h, y.1)], by rw [e₁, List.append_assoc]; rfl, fun a => ?_, fun l' U' hU => ?_⟩
    · rw [e₂, (ro_at hy).2 _ (by simp)]
    · have : U' (.inl (.hash h)) = some y.1 := hU _ _ (lazy_grows law₂ _ _ r hr _ _ (ro_at hy).1)
      rw [e, lawWith_seq, lawWith_call, ro_some _ this, PMF.pure_bind, List.append_assoc]
      exact e₃ _ _ hU
/-- What follows honest code reads the list as a set. -/
def Blind' (K : α × Book p.N π × Log p π → Tabs p π β) (φ : β → ℝ≥0∞) : Prop :=
  ∀ a b l l' U, LogEq l l' → val law₂ (K (a, b, l)) φ U ≤ val law₂ (K (a, b, l')) φ U
theorem Blind'.serve {K : α × Book p.N π × Log p π → Tabs p π β} {φ} (h : Blind' K φ) (c : Code p π α) (bk) {l l' : Log p π}
    (e : LogEq l l') (U) : val law₂ (c.serve (hostL z ν inlaid m) (bk, l) >>= K) φ U ≤
      val law₂ (c.serve (hostL z ν inlaid m) (bk, l') >>= K) φ U := by
  rw [serve_append z ν inlaid m c bk l, serve_append z ν inlaid m c bk l', bind_map_left, bind_map_left, val_seq, val_seq]
  exact mean_mono _ fun r _ => h _ _ _ _ _ (e.append _)
theorem twice {ε : ℝ≥0∞} {c : Code p π γ} (hc : Hashes c) (R : γ → Code p π α) (R' : γ → γ → Code p π α)
    {K : α × Book p.N π × Log p π → Tabs p π β} {φ} (h1 : ∀ b, φ b ≤ 1) (hB : Blind' K φ) (bk l) (U : Known p π)
    (h : ∀ y l' (U' : Known p π), (∀ a, U' (.inr a) = U (.inr a)) →
      Close law₂ ε ((R y).serve (hostL z ν inlaid m) (bk, l')) ((R' y y).serve (hostL z ν inlaid m) (bk, l')) U') :
    val law₂ ((c >>= R).serve (hostL z ν inlaid m) (bk, l) >>= K) φ U ≤
      val law₂ ((c >>= fun y => c >>= R' y).serve (hostL z ν inlaid m) (bk, l) >>= K) φ U + ε := by
  rw [serve_seq, serve_seq, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, val_seq, val_seq,
    ← mean_const (lawWith (ro law₂) (c.serve (hostL z ν inlaid m) (bk, l)) U) ε, ← mean_add]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨k, e₁, e₂, e₃⟩ := hc.rerun bk l U r hr
  rw [e₁, serve_seq, LawfulMonad.bind_assoc, val_seq _ (c.serve _ _), e₃ _ _ fun _ _ => id, mean_pure]
  refine (h r.1.1 (k ++ l) r.2 e₂ β K φ h1).trans (add_le_add (hB.serve _ bk (fun a => ?_) _) le_rfl)
  simp only [List.mem_append, ← or_assoc, or_self]

variable {enc : Use × Digest → Bytes}
abbrev KE (a : Address) : Late.In (kinds p π) ⊕ Side p π := .inr (.inr (.inr a))
/-- A tag that the table lacks is met only by a guess. -/
theorem close_tag {sid : Digest} {i l : ℕ} (hl : l ≤ p.T) (hd : m.Dealt sid i) (y : Digest) (a : Key) (s) {U : Known p π} {v}
    (hk : U (KE (sid, i)) = some v) (hn : U (PT sid i l y) = none) :
    Close law₂ (2 ^ 256)⁻¹ ((do (fun (t : Key) => a = t) <$> ask (.tag (← ask (.tagKey (nth v l) sid i l)) sid i l y) :
      Code p π Prop).serve (hostL z ν inlaid m) s) (pure (False, s)) U := by
  have e : (do (fun (t : Key) => a = t) <$> ask (.tag (← ask (.tagKey (nth v l) sid i l)) sid i l y) :
      Code p π Prop).serve (hostL z ν inlaid m) s =
      call (R := Two Late.In.Out Side.Out) (KE (sid, i)) >>= fun d =>
        (if nth d l = nth v l then priv (.tagKey (nth v l) sid i l) else pub (.tagKey (nth v l) sid i l)) >>= fun (k : Key) =>
          call (R := Two Late.In.Out Side.Out) (KE (sid, i)) >>= fun d' =>
            call (R := Two Late.In.Out Side.Out) (PV (.tagKey (nth d' l) sid i l)) >>= fun (k' : Key) =>
              (fun (t : Key) => (a = t, s)) <$> if k = k' then priv (.tag 0 sid i l y) else pub (.tag k sid i l y) := by
    simp only [serve_seq, serve_map, ask, serve_call, hostL, look, hl, hd, logOf, and_self, if_true, id_map, drawn,
      _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc, Functor.map_map]
    rfl
  rw [e]
  refine close_read _ fun d U₁ h₁ o₁ s₁ => ?_
  cases s₁ _ hk
  rw [if_pos rfl]
  refine close_read (PV (.tagKey (nth v l) sid i l)) fun k U₂ h₂ o₂ _ => close_read _ fun d' U₃ h₃ o₃ s₃ => ?_
  cases s₃ _ ((o₂ _ (by simp)).trans h₁)
  refine close_read _ fun k' U₄ h₄ o₄ s₄ => ?_
  cases s₄ _ ((o₃ _ (by simp)).trans h₂)
  rw [if_pos rfl]
  refine close_guess (ν := law₂) (PT sid i l y) a (·, s) ?_ ?_
  · rw [o₄ _ (by simp), o₃ _ (by simp), o₂ _ (by simp), o₁ _ (by simp), hn]
  · show unif Key a ≤ _
    simp only [PMF.uniformOfFintype_apply, Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
    norm_num
theorem close_valid {x : Proc p π} {b : Batch p π} (hd : m.Dealt b.sid (x.num x.party)) (hl : ∀ i, (b.M i).isSome → x.num i ≤ p.T)
    (inj : ∀ i j, (b.M i).isSome → (b.M j).isSome → x.num i = x.num j → i = j) (y : Party p → Digest) (τ : Proofs p π)
    (F : Finset (Party p) → Code p π α) (s) {U : Known p π} {v} (hk : U (KE (b.sid, x.num x.party)) = some v)
    (hv : ∀ i, (b.M i).isSome → x.out i = nth v (x.num i))
    (hn : ∀ i, (b.M i).isSome → ¬ Made m.state x b y i → U (PT b.sid (x.num x.party) (x.num i) (y i)) = none) :
    Close law₂ (p.N * (2 ^ 256)⁻¹) ((valid enc x b y τ >>= F).serve (hostL z ν inlaid m) s)
      ((valid enc x b y (valid' m.state x b y τ) >>= F).serve (hostL z ν inlaid m) s) U := by
  rw [valid, valid, bind_map_left, bind_map_left, serve_seq, serve_seq]
  refine Close.left ?_ _
  refine close_each _ _ _ (fun i U => U (KE (b.sid, x.num x.party)) = some v ∧
    ((b.M i).isSome → ¬ Made m.state x b y i → U (PT b.sid (x.num x.party) (x.num i) (y i)) = none)) (fun i s U hU => ?_)
    (fun i j s U ne hU r hr => ?_) s U fun i => ⟨hk, hn i⟩
  · by_cases hi : (b.M i).isNone
    · simp only [if_pos hi]; exact Close.refl _ _ _
    have hi' : (b.M i).isSome := by simpa [Option.isSome_iff_ne_none] using hi
    simp only [if_neg hi]
    unfold valid'
    rcases e : τ i with _ | a | sg
    · exact Close.refl _ _ _
    · by_cases h : Made m.state x b y i
      · simp only [if_pos (show i ∈ p.C ∨ _ from h)]; exact Close.refl _ _ _
      · simp only [if_neg (show ¬ (i ∈ p.C ∨ _) from h)]
        rw [hv i hi']; exact close_tag (hl i hi') hd (y i) a s hU.1 (hU.2 hi' h)
    · exact Close.refl _ _ _
  · refine ⟨lazy_grows law₂ _ U r hr _ _ hU.1, fun hj h => by_contra fun c => ?_⟩
    refine fills (P := (· ≠ PT b.sid (x.num x.party) (x.num j) (y j))) (post := fun _ => True) ?_ (fun a ha e => ha (e ▸ hU.2 hj h)) r hr _ c rfl
    have rd (w : In p π) (hw : ∀ k, w ≠ .tag k b.sid (x.num x.party) (x.num j) (y j)) (s) :
        Path (· ≠ PT b.sid (x.num x.party) (x.num j) (y j)) (fun _ _ => True) (fun _ => True) ((ask w).serve (hostL z ν inlaid m) s) := by
      rw [ask, serve_call]
      exact ((look_tags z ν True False inlaid m w).mono (fun a ha e => let ⟨⟨k, e'⟩, _⟩ := ha _ _ _ _ e; hw k e') fun _ => id).map fun _ _ => trivial
    by_cases hi : (b.M i).isNone
    · rw [if_pos hi]; trivial
    rw [if_neg hi]
    rcases valid' m.state x b y τ i with _ | a | sg
    · trivial
    · dsimp only
      rw [serve_seq]
      refine (rd _ (fun _ e => by cases e) _).bind fun _ _ => ?_
      rw [serve_map]
      exact (rd _ (fun k e => ne (inj i j (by simpa [Option.isSome_iff_ne_none] using hi) hj (In.tag.inj e).2.2.2.1)) _).map fun _ _ => trivial
    · dsimp only [checked, Option.elim]
      split <;> trivial

variable [Inhabited π.kem.EK] {ω : Late.Draws (kinds p π)} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
/-- The keys of a dealt address are already drawn. -/
theorem keys_drawn {l : Log p π} {U : Known p π} (S : ∀ T : Table p π, Extends T U → Sound T z ν inlaid enc m l) {n : ℕ} {x b}
    (hx : m.state.procs[n]? = some x) (hb : x.batch = some b) :
    ∃ v, U (KE (b.sid, x.num x.party)) = some v ∧ ∀ i, (b.M i).isSome → x.out i = nth v (x.num i) := by
  have all (T : Table p π) (hT : Extends T U) : ∀ i, (b.M i).isSome → x.out i = nth (T (KE (b.sid, x.num x.party))) (x.num i) :=
    (((S T hT).procs n x hx).dealt b hb).1
  obtain ⟨T, hT⟩ := exists_extends law₂ U
  cases e : U (KE (b.sid, x.num x.party)) with
  | some v => exact ⟨v, rfl, hT _ _ e ▸ all T hT⟩
  | none =>
    have F := (S T hT).procs n x hx
    obtain ⟨w, hw⟩ := exists_ne (x.out x.party)
    have := all (update T (KE (b.sid, x.num x.party)) fun _ => w) (fun a v h => by
      rw [update_of_ne (fun c => by subst c; rw [e] at h; cases h)]; exact hT a v h) x.party (by rw [(F.listed b hb).2.1]; rfl)
    rw [update_self, nth, dif_pos (Nat.lt_succ_of_le (F.num_le F.member))] at this
    exact (hw this.symm).elim
theorem near_drive {l : Log p π} {U : Known p π} (S : ∀ T : Table p π, Extends T U → Sound T z ν inlaid enc m l) (hc : ¬ Clash l) (hC : Clean m U)
    (g) (mv : Move p π) {K : (Sent p π × State p π) × Book p.N π × Log p π → Tabs p π β} {φ} (h1 : ∀ b, φ b ≤ 1) (hB : Blind' K φ) :
    val law₂ ((drive enc mat Γ H E z.public mv m.state).serve (hostL z ν inlaid { m with gifts := g }) (m.book, l) >>= K) φ U ≤
      val law₂ ((sieve Γ H E { m with gifts := g } mv >>= fun mv' => drive enc mat Γ H E z.public mv' m.state).serve
        (hostL z ν inlaid { m with gifts := g }) (m.book, l) >>= K) φ U + p.N * (2 ^ 256)⁻¹ := by
  unfold sieve
  dsimp only
  cases hx : m.state.procs[mv.proc]? with
  | none => exact le_self_add
  | some x =>
  cases hb : x.batch with
  | none => simp only [hb]; exact le_self_add
  | some b =>
  simp only [hb]
  split
  · exact le_self_add
  rename_i ho
  obtain ⟨T, hT⟩ := exists_extends law₂ U
  obtain ⟨v, hk, hv⟩ := keys_drawn S hx hb
  have F := (S T hT).procs _ x hx
  have cv (y τ) (G : Finset (Party p) → Code p π (Sent p π × State p π)) (s) (U' : Known p π) (hU : ∀ a, U' (.inr a) = U (.inr a)) :=
    close_valid (z := z) (ν := ν) (inlaid := inlaid) (m := { m with gifts := g }) (enc := enc) ⟨_, F.address b hb, rfl⟩
      (fun i hi => F.num_le (F.within b hb i hi)) (fun i j hi hj => F.num_inj (F.within b hb i hi) (F.within b hb j hj)) y τ G s (U := U')
      ((hU _).trans hk) hv fun i hi h => (hU _).trans (by_contra fun c =>
        ((permit_iff (S T hT) hc (List.mem_of_getElem? hx) hb hi).1 (hC.2 _ _ _ _ c)).elim ho h)
  have lv {V} (e : live x = some V) : x.halted = false ∧ x.seen = some V := by
    unfold live at e; cases h : x.halted <;> simp_all
  split
  · next V n τ e =>
    obtain ⟨hh, hs⟩ := lv e
    simp only [Move.proc] at hx
    simp only [bind_map_left, drive, Move.proc, hx, hb, Option.elim, step, hh, hs]
    refine twice (.one _) _ _ h1 hB _ _ _ fun y l' U' hU => ?_
    split
    · exact cv _ _ _ _ _ hU
    · exact Close.refl _ _ _
  · next V n P τ e =>
    obtain ⟨hh, hs⟩ := lv e
    simp only [Move.proc] at hx
    simp only [bind_map_left, drive, Move.proc, hx, hb, Option.elim, step, hh, hs]
    refine twice (.each fun _ => (Hashes.one _).bind fun _ => .one _) _ _ h1 hB _ _ _ fun y l' U' hU => ?_
    split
    · exact cv _ _ _ _ _ hU
    · exact Close.refl _ _ _
  · simp only [Move.proc] at hx
    simp only [bind_map_left, drive, Move.proc, hx, hb, Option.elim, step]
    exact twice (.one _) _ _ h1 hB _ _ _ fun y l' U' hU => cv _ _ _ _ _ hU
  · exact le_self_add

theorem nearStep : NearStep := by
  intro p π _ z ω enc mat Γ H E x m l U hG hC β K φ h1 hB
  have e₁ : ((1 : Stage) = 3) = ((2 : Stage) = 3) := by rw [eq_false (by decide : ¬ (1 : Stage) = 3), eq_false (by decide : ¬ (2 : Stage) = 3)]
  have e₀ : ((1 : Stage) = 0) = ((2 : Stage) = 0) := by rw [eq_false (by decide : ¬ (1 : Stage) = 0), eq_false (by decide : ¬ (2 : Stage) = 0)]
  rcases x with x | mv
  · rw [host_read, host_read, e₀, e₁]; exact le_self_add
  by_cases hc : Stop z (m, l)
  · rw [host_stop _ _ _ _ _ _ _ _ mv hc, host_stop _ _ _ _ _ _ _ _ mv hc]; exact le_self_add
  rw [host_move _ _ _ _ _ _ _ _ mv hc, host_move _ _ _ _ _ _ _ _ mv hc]
  rcases moveAt_cases enc mat Γ H E mv m with ⟨n, M, a, o, x, -, -, h⟩ | ⟨-, h⟩
  · rw [h, h]; unfold dealAt; rw [e₁]; exact le_self_add
  obtain ⟨g, hg⟩ := noted_eq z Γ H E m mv
  rw [h, h, hg, otherAt, otherAt, inside_hostL, inside_hostL, e₁, otherCode, otherCode, if_pos (by decide), if_neg (by decide)]
  simp only [bind_map_left, Sum.isRight_inr, Bool.toNat_true, Nat.cast_one, one_mul]
  refine near_drive (hG.resolve_left hc) (fun c => hc (.inl c)) hC g mv h1 fun a b l₁ l₂ U e => ?_
  unfold settle
  dsimp only
  by_cases h : Clash l₁ ∨ Touch z b
  · rw [if_pos h, if_pos ((or_congr_left e.clash).1 h)]; exact hB _ _ _ _ _ e
  · rw [if_neg h, if_neg (mt (or_congr_left e.clash).2 h)]; exact hB _ _ _ _ _ e
end Gyre.Records.Typed.Lifted.Scrub
