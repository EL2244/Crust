import LowerBounds.Generic.Outside.Proof.Join
/-! # Witnesses: the game can be played and won, and the premises hold together at 17 of 25 -/
noncomputable section
namespace LowerBounds.Generic.Outside.Witness
open Classical Finset Function Common LowerBounds.Exact
open Graupel (Party Key)
open Graupel.Outside (Vouchers Member member G TagInput)

theorem pr_one {α : Type} (p : Game α) (ev : α → Prop) (h : ∀ a ∈ (Exact.law p).support, ev a) : Env.closed.Pr (ev <$> p) = 1 := by
  rw [pr_closed, law_map, mean_map, mean_congr _ (g' := fun _ => 1) fun a ha => ind_pos (h a ha), mean_const, ENNReal.toReal_one]
theorem pr_zero (p : Game Prop) (h : ∀ a ∈ (Exact.law p).support, ¬ a) : Env.closed.Pr p = 0 := by
  rw [pr_closed, mean_congr _ (g' := fun _ => 0) fun a ha => ind_neg (h a ha), mean_const, ENNReal.toReal_zero]

variable {S : Signer} {K : Type} {ρ : Params S K} {E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m} (Λ : Form ρ E)
/-- A forger that asks nothing. -/
def idle (C : Finset (Fin ρ.N)) (bad : Finset Member) (out : Bytes × S.Γ.Sig) : Λ.Forger := ⟨C, bad, fun _ => pure out⟩
/-- An honest coordinator: it asks the evaluator `e` for vouchers on the true data, and hands the true vectors to signer `i`. -/
def asker (C : Finset (Fin ρ.N)) (bad : Finset Member) (e : Member) (i : Fin ρ.N) (msg : Bytes) (out : Bytes × S.Γ.Sig) :
    Λ.Forger := ⟨C, bad, fun v =>
  let d : Λ.Fixed := ⟨v.1.1, v.1.2.1, v.1.2.2.1, v.2.1, Λ.rest⟩
  call (R := Form.Request.Ans) (.evaluate e d (S.rep d.pk msg)) >>= fun w =>
  call (R := Form.Request.Ans) (.sign i msg (Λ.truth d (S.rep d.pk msg)) fun e' => if e' = e then w (Λ.party i) else none) >>=
    fun _ => pure out⟩
theorem asker_asks (C bad e i msg out v) : ((asker Λ C bad e i msg out).run v).Calls Λ.isSign 1 :=
  ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
/-- Each voucher of `e` for `i` passes at `i`. -/
def Serves (e : Member) (i : Party) : Prop := ∀ k ∈ Λ.dealt.support, ∀ s, ∃ w,
  Λ.W.vouch (k.2.1 e) e s i = some w ∧ Λ.W.test k.1 (k.2.2 i) e i s w

/-- If vouchers of `n₁` and `n₂` members pass one by one, the test of a light signer passes. -/
theorem runs (k : Λ.W.Dealt) (i : Party) (s : Vouched) (words : Member → Option Λ.W.Word) (F₁ F₂ : Finset Member)
    (h₁ : F₁ ⊆ Λ.outside) (h₂ : F₂ ⊆ Λ.inside) (c₁ : Λ.n₁ ≤ #F₁) (c₂ : Λ.n₂ ≤ #F₂)
    (ok : ∀ e ∈ F₁ ∪ F₂, ∃ w, words e = some w ∧ Λ.W.test k.1 (k.2.2 i) e i s w) :
    Λ.passes (Q := Empty) (R := fun _ => Unit) (fun c => pure (Λ.plain k c)) i s words = pure True := by
  have at' (e) (he : e ∈ F₁ ∪ F₂) : Λ.okAt k i s words e := by
    obtain ⟨w, w1, w2⟩ := ok e he
    unfold Form.okAt
    rw [if_pos (show e ∈ Λ.members from union_subset_union h₁ h₂ he), w1]
    exact w2
  rw [Form.passes_plain]
  exact congrArg _ (eq_true ⟨c₁.trans (card_le_card fun e he => mem_filter.2 ⟨h₁ he, at' e (mem_union_left _ he)⟩),
    c₂.trans (card_le_card fun e he => mem_filter.2 ⟨h₂ he, at' e (mem_union_right _ he)⟩)⟩)
/-- A count above its list meets (V) beside any corrupt evaluators, and no test of a light signer passes. -/
theorem idle_form (h : #Λ.outside < Λ.n₁) : (∀ A, Λ.Premise A) ∧ ∀ k i s words,
    Λ.passes (Q := Empty) (R := fun _ => Unit) (fun c => pure (Λ.plain k c)) i s words = pure False :=
  ⟨fun _ => .inl ((card_le_card inter_subset_left).trans_lt h), fun k i s words => by
    rw [Form.passes_plain]
    exact congrArg _ (eq_false fun x => absurd (x.1.trans (card_filter_le _ _)) (not_le.2 h))⟩
/-- A voucher that deterministic ML-DSA-87 returns, under a key made within the loop bounds, passes its verifier. -/
theorem signatures_pass (X b ctx xi pk sk M σ) (hk : Fips204.keyGen Fips204.ml87 X b xi = some (pk, sk))
    (hs : (deterministic87 X b ctx).sign sk M = some σ) : (deterministic87 X b ctx).verify pk M σ := by
  have c := Fips204.Main.correct Fips204.ml87 (.inr (.inr rfl)) X b pk sk
  obtain ⟨-, l, p⟩ := c.1 xi hk
  exact (c.2 l p M (List.replicate 32 0) ctx [] σ).2.2.1 (Option.join_eq_some_iff.1 hs)
/-- A field behind its length in unary. -/
def framed (x : Bytes) : Bytes := List.replicate x.length 1 ++ 0 :: x
theorem framed_inj : ∀ {x y a b : Bytes}, framed x ++ a = framed y ++ b → x = y ∧ a = b := by
  have len : ∀ (m n : ℕ) (u v : Bytes), List.replicate m 1 ++ 0 :: u = List.replicate n 1 ++ 0 :: v → m = n ∧ u = v := by
    intro m
    induction m with
    | zero => intro n u v h; cases n <;> simp_all [List.replicate_succ]
    | succ m ih =>
      intro n u v h
      cases n with
      | zero => simp [List.replicate_succ] at h
      | succ n => simpa using ih n u v (by simpa [List.replicate_succ] using h)
  intro x y a b h
  obtain ⟨h1, h2⟩ := len _ _ (x ++ a) (y ++ b) (by simpa [framed] using h)
  exact List.append_inj h2 h1
/-- Fields behind their lengths have one reading, and plain concatenation has not. -/
theorem encodings : Injective (fun s : Vouched => framed s.1 ++ (framed s.2.1 ++ s.2.2)) ∧
    ¬ Injective fun s : Vouched => s.1 ++ s.2.1 ++ s.2.2 :=
  ⟨fun _ _ h => let ⟨h1, h2⟩ := framed_inj h; Prod.ext h1 (Prod.ext (framed_inj h2).1 (framed_inj h2).2),
    fun h => by simpa using @h ([0], [], []) ([], [0], []) rfl⟩

variable [Fintype K] [Nonempty K]
/-- The game can be won. -/
theorem won (C bad) (σ : S.Γ.Sig) (h : ∀ pk, S.Γ.verify pk [] σ = pure True) :
    Λ.chance (idle Λ C bad ([], σ)) (·.won) = 1 := by
  refine pr_one _ _ fun r hr => ?_
  simp only [Form.run_eq, Form.after, idle, serve_pure, prog_pure_bind, h, via_pure, law_bind, law_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
  obtain ⟨k, -, u, -, rfl⟩ := hr
  simp
/-- With one trusted server, an honest light signer takes the true vectors and answers, for sure. -/
theorem served (C bad e i msg out) (h1 : Λ.outside = {e}) (h2 : Λ.n₁ = 1) (h3 : Λ.n₂ = 0) (he : e ∉ bad) (hi : i ∉ C)
    (hl : i ∈ Λ.light) (hs : Serves Λ e (Λ.party i)) :
    Λ.chance (asker Λ C bad e i msg out) (fun r => r.notes.signed = [msg] ∧ r.notes.took ≠ [] ∧ ¬ Λ.Untrue r) = 1 := by
  refine pr_one _ _ fun r hr => ?_
  have hm : e ∈ Λ.members := by simp [Form.members, h1]
  rw [Form.run_eq, law_bind, law_sample, PMF.mem_support_bind_iff] at hr
  obtain ⟨k, hk, hr⟩ := hr
  rw [law_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  have ok (s) : Λ.Ok k (Λ.party i) s fun e' => if e' = e then Λ.plain k (.vouch e s) (Λ.party i) else none := by
    obtain ⟨w, w1, w2⟩ := hs k hk s
    refine ⟨?_, by simp [h3]⟩
    rw [h2, h1]
    refine card_pos.2 ⟨e, mem_filter.2 ⟨mem_singleton_self _, ?_⟩⟩
    simp only [Form.okAt, if_pos hm, if_true, Form.plain, w1]
    exact w2
  simp only [Form.after, asker, Common.serve_seq, Common.serve_call, Form.replies, mem_sdiff, hm, he, hi, hl, not_false_iff,
    and_self, if_true, if_false, Form.passes_plain, prog_map_eq, prog_pure_bind, Form.shown, Vouchers.shown, ok,
    prog_bind_assoc, serve_pure, law_bind, law_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
  obtain ⟨p, -, b, -, rfl⟩ := hr
  simp [Form.Untrue]

/-- The form with tags on given lists. -/
def tagForm (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m) (small : ρ.N ≤ 128) (tag : Key → TagInput Vouched → Key)
    (outside inside : Finset Member) (hash : Hashed ρ E Unit → Bytes) (n₁ n₂ : ℕ) (light : Finset (Fin ρ.N)) : Form ρ E :=
  ⟨small, tags tag fun e i => e ∈ outside ∪ inside ∧ i.val < ρ.N ∧ e ≠ member i, hash, outside, inside, n₁, n₂, light, []⟩
omit [Fintype K] [Nonempty K] in
theorem dealt_tags {T : Type} (tag : Key → TagInput T → Key) (pair) (k)
    (hk : k ∈ ((Env.random G.dist).law (tags tag pair).deal).support) :
    ∃ ks : Pairs → Key, k = ((), fun e i => ks (number e i), fun i e => ks (number e i)) := by
  rw [Env.law_map, PMF.mem_support_map_iff] at hk
  obtain ⟨ks, -, rfl⟩ := hk
  exact ⟨ks, rfl⟩
omit [Fintype K] [Nonempty K] in
/-- Tags pass at their receiver. -/
theorem tags_serve (small tag outside inside hash n₁ n₂ light) (e : Member) (i : Fin ρ.N) (he : e ∈ outside ∪ inside)
    (hne : e ≠ member (i.castLE small)) : Serves (tagForm ρ E small tag outside inside hash n₁ n₂ light) e (i.castLE small) := by
  intro k hk s
  obtain ⟨ks, rfl⟩ := dealt_tags _ _ k hk
  exact ⟨_, if_pos ⟨he, i.isLt, hne⟩, ⟨he, i.isLt, hne⟩, rfl⟩

/-- The first `c` parties, and the numbers from `a` to under `b`. -/
def first (c : ℕ) : Finset (Fin 25) := {i | i.val < c}
def numbers (a b : ℕ) : Finset Member := {e | a ≤ e.val ∧ e.val < b}
/-- The forms as counts `n₁` and `n₂`, corrupt holders and corrupt outsiders. -/
def forms : List (ℕ × ℕ × ℕ × ℕ) := [(1, 0, 16, 0), (2, 0, 16, 1), (3, 0, 16, 2), (0, 9, 8, 3), (1, 9, 16, 0), (1, 9, 8, 3)]
theorem counts : ∀ r ∈ forms, let bad := numbers 0 r.2.2.1 ∪ numbers 128 (128 + r.2.2.2)
    r.1 ≤ #(numbers 128 131) ∧ r.2.1 ≤ #(numbers 0 25) ∧ 1 ≤ r.1 + r.2.1 ∧ #(first r.2.2.1) = r.2.2.1 ∧
      (#(numbers 128 131 ∩ bad) < r.1 ∨ #(numbers 0 25 ∩ bad) < r.2.1) ∧ #(first r.2.2.1 ∪ first 16) + 1 = 17 := by
  decide +kernel
omit [Fintype K] [Nonempty K] in
/-- **At 17 of 25**, with three outsiders and all holders listed and all signers light. In each entry of `forms` the counts
fit the lists, and (V), the premises of the base and the margin for decoding hold together, beside `c` corrupt holders, who
are corrupt evaluators too, and `o` corrupt outsiders. The encryption has no secrecy. -/
theorem rows (B' Q : ℕ) (encode : Option S.Γ.Sig → Fin 26473 → Bool) (prf : K → Bytes → S.Coins) (blank : S.Γ.SK × K)
    (out : Bytes × S.Γ.Sig) (tag : Key → TagInput Vouched → Key) :
    let ρ := real B' encode prf blank
    ∃ E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m, Margin ρ E B' ∧ ∀ hash,
      ∀ n₁ n₂ c o, (n₁, n₂, c, o) ∈ forms →
      let Λ := tagForm ρ E (show 25 ≤ 128 by decide) tag (numbers 128 131) (numbers 0 25) hash n₁ n₂ univ
      let A := idle Λ (first c) (numbers 0 c ∪ numbers 128 (128 + o)) out
      n₁ ≤ #Λ.outside ∧ n₂ ≤ #Λ.inside ∧ 1 ≤ n₁ + n₂ ∧ #A.corrupt = c ∧ Λ.Premise A ∧ Λ.Bounded A 0 0 0 ∧
        Premises ρ E B' Q (pad ρ E (Λ.lift A) (first 16)) := by
  intro ρ
  obtain ⟨E, B, ⟨h1, h2, h3, -, -⟩, h4, -⟩ := real_witness B' Q encode prf blank out
  refine ⟨E, h4, fun hash n₁ n₂ c o hrow => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := counts _ hrow
  exact ⟨c1, c2, c3, c4, c5, fun _ => ⟨trivial, trivial, trivial⟩, h1, h2, h3, c6,
    pad_asks ρ E _ _ Q (Form.lift_asks _ _ Q fun _ => trivial)⟩
theorem run_tags (small tag hash C bad e i msg out) (he : e ∉ bad) (hi : i ∉ C) (hne : e ≠ member (i.castLE small)) :
    let Λ := tagForm ρ E small tag {e} ∅ hash 1 0 univ
    let A := asker Λ C bad e i msg out
    Λ.Premise A ∧ (pad ρ E (Λ.lift A) ∅).corrupt = C ∧ Asks ρ E (pad ρ E (Λ.lift A) ∅) 1 ∧
      Λ.chance A (fun r => r.notes.signed = [msg] ∧ r.notes.took ≠ [] ∧ ¬ Λ.Untrue r) = 1 := by
  intro Λ A
  exact ⟨.inl (by rw [show Λ.outside ∩ A.bad = ∅ from singleton_inter_of_notMem he]; exact zero_lt_one), union_empty _,
    pad_asks ρ E _ _ 1 (Λ.lift_asks A 1 (asker_asks Λ _ _ _ _ _ _)),
    served Λ _ _ _ _ _ _ rfl rfl rfl he hi (mem_univ _)
      (tags_serve _ tag _ _ hash 1 0 univ e i (mem_union_left _ (mem_singleton_self _)) hne)⟩
attribute [local irreducible] first numbers in
/-- **A run at 17 of 25**, with one trusted server, tags and 16 corrupt holders. (V), the premises of the base and the margin
hold, and an honest light signer takes the true vectors and answers, for sure. -/
theorem run_at_size (B' : ℕ) (encode : Option S.Γ.Sig → Fin 26473 → Bool) (prf : K → Bytes → S.Coins) (blank : S.Γ.SK × K)
    (out : Bytes × S.Γ.Sig) (tag : Key → TagInput Vouched → Key) (msg : Bytes) :
    let ρ := real B' encode prf blank
    ∃ E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m, Margin ρ E B' ∧ ∀ hash,
      let Λ := tagForm ρ E (show 25 ≤ 128 by decide) tag {128} ∅ hash 1 0 univ
      let A := asker Λ (first 16) (numbers 0 16) 128 (16 : Fin 25) msg out
      Λ.Premise A ∧ Premises ρ E B' 1 (pad ρ E (Λ.lift A) ∅) ∧
        Λ.chance A (fun r => r.notes.signed = [msg] ∧ r.notes.took ≠ [] ∧ ¬ Λ.Untrue r) = 1 := by
  intro ρ
  obtain ⟨E, B, ⟨h1, h2, h3, -, -⟩, h4, -⟩ := real_witness B' 1 encode prf blank out
  refine ⟨E, h4, fun hash => ?_⟩
  have c2 : #(first 16) = 16 := by decide +kernel
  have c3 : (128 : Member) ∉ numbers 0 16 := by decide +kernel
  have c4 : (16 : Fin 25) ∉ first 16 := by decide +kernel
  have c5 : (128 : Member) ≠ member ((16 : Fin 25).castLE (by decide)) := by decide +kernel
  obtain ⟨r1, r0, r2, r3⟩ := run_tags (ρ := ρ) (E := E) (show 25 ≤ 128 by decide) tag hash (first 16) (numbers 0 16) 128
    (16 : Fin 25) msg out c3 c4 c5
  exact ⟨r1, ⟨h1, h2, h3, congrArg (· + 1) ((congrArg card r0).trans c2), r2⟩, r3⟩

end LowerBounds.Generic.Outside.Witness
