import LowerBounds.Generic.Outside.Proof.Replies
import Graupel.Outside.Proof.Signatures
/-! # From vouchers to true bytes -/
noncomputable section
namespace LowerBounds.Generic.Outside.Form
open Classical Finset Function Common LowerBounds.Exact
open Graupel (Party Key)
open Graupel.Outside (Vouchers Member member G)
open scoped ENNReal
variable {S : Signer} {K : Type} {ρ : Params S K} {E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m} (Λ : Form ρ E) (A : Λ.Forger)

/-- The line that a check leaves in the book. -/
def line (k : Λ.W.Dealt) : Λ.Check → Λ.W.Book → Λ.W.Book
  | .vouch e s, b => ((e, s) :: b.1, b.2)
  | .test e i s w, b => if Λ.W.test k.1 (k.2.2 i) e i s w then (b.1, (e, i, s, w) :: b.2) else b
/-- The answers from the records, with the book. -/
def booked (k : Λ.W.Dealt) (c : Λ.Check) (b : Λ.W.Book) : Game (c.Ans × Λ.W.Book) := pure (Λ.plain k c, Λ.line k c b)
def Grows (b b' : Λ.W.Book) : Prop := b'.1 = b.1 ∧ b.2 ⊆ b'.2

/-- What the book shows of the notes. -/
structure Tied (d : Λ.Fixed) (n : Λ.Notes) (b : Λ.W.Book) : Prop where
  vouched : ∀ x ∈ b.1, ∃ y ∈ n.asked, x.2 = Λ.string y.1 y.2 (Λ.truth y.1 y.2)
  took : Λ.Premise A → ∀ x ∈ n.took, ∃ e ∉ A.bad, ∃ i ∉ A.held, ∃ w, (e, i, Λ.string d x.1 x.2, w) ∈ b.2
  named : ∀ e ∈ n.named, ∃ i ∉ A.held, ∃ mu h w, (e, i, (Λ.hash (Λ.named d), mu, h), w) ∈ b.2 ∧
    h ≠ Λ.hash (.vectors (Λ.truth d mu))
variable {Λ A} in
theorem Tied.grow {d n b b'} (t : Λ.Tied A d n b) (g : Λ.Grows b b') : Λ.Tied A d n b' :=
  ⟨fun x hx => t.vouched x (g.1 ▸ hx),
    fun v x hx => let ⟨e, h1, i, h2, w, h3⟩ := t.took v x hx; ⟨e, h1, i, h2, w, g.2 h3⟩,
    fun e he => let ⟨i, h1, mu, h, w, h2, h3⟩ := t.named e he; ⟨i, h1, mu, h, w, g.2 h2, h3⟩⟩

theorem held_iff (i : Fin ρ.N) : Λ.party i ∈ A.held ↔ i ∈ A.corrupt :=
  ⟨fun h => by obtain ⟨j, hj, e⟩ := mem_image.1 h; exact Fin.castLE_injective _ e ▸ hj, mem_image_of_mem _⟩
/-- Under (V), a list that passes holds a voucher of an honest member that passes. -/
theorem honest_one (v : Λ.Premise A) {k i s words} (h : Λ.Ok k i s words) : ∃ e ∉ A.bad, Λ.okAt k i s words e := by
  by_contra hn
  push Not at hn
  have sub (L : Finset Member) : #{e ∈ L | Λ.okAt k i s words e} ≤ #(L ∩ A.bad) := card_le_card fun e he => by
    rw [mem_filter] at he
    exact mem_inter.2 ⟨he.1, by_contra fun b => hn e b he.2⟩
  have h1 := sub Λ.outside
  have h2 := sub Λ.inside
  have := h.1; have := h.2
  rcases v with v | v <;> omega

section Host
variable (k : Λ.W.Dealt)
abbrev low (c : Λ.Check) (b : Λ.W.Book) : PMF (c.Ans × Λ.W.Book) := law (Λ.booked k c b)
theorem low_call (c b) : lawWith (Λ.low k) (call c) b = .pure (Λ.plain k c, Λ.line k c b) := (lawWith_call _ _ _).trans (law_pure _)
theorem test_grows (e i s w b) : Λ.Grows b (Λ.line k (.test e i s w) b) := by
  simp only [line]; split
  exacts [⟨rfl, List.subset_cons_self _ _⟩, ⟨rfl, List.Subset.refl _⟩]
theorem passes_low (i s words b) : ∀ r ∈ (lawWith (Λ.low k) (Λ.passes call i s words) b).support,
    r.1 = Λ.Ok k i s words ∧ Λ.Grows b r.2 ∧ ∀ e, Λ.okAt k i s words e → ∃ w, (e, i, s, w) ∈ r.2.2 := by
  intro r hr
  rw [passes, mem_lawWith_seq] at hr
  obtain ⟨y, hy, hr⟩ := hr
  rw [mem_lawWith_pure] at hr
  have := each_notes (Λ.low k) _ (Λ.okAt k i s words) (Le := Λ.Grows) (fun _ => ⟨rfl, List.Subset.refl _⟩)
    (fun a b => ⟨b.1.trans a.1, List.Subset.trans a.2 b.2⟩) (fun e b => Λ.okAt k i s words e → ∃ w, (e, i, s, w) ∈ b.2)
    (fun e a b g h o => (h o).imp fun w m => g.2 m) (fun e b r hr => ?_) b y hy
  · subst hr; exact ⟨by rw [this.1]; rfl, this.2⟩
  unfold okAt
  split at hr
  · rename_i hm
    rw [if_pos hm]
    cases hw : words e with
    | none => rw [hw] at hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨rfl, ⟨rfl, List.Subset.refl _⟩, False.elim⟩
    | some w =>
      rw [hw, Option.elim_some, low_call, PMF.mem_support_pure_iff] at hr
      subst hr
      refine ⟨rfl, Λ.test_grows k e i s w b, fun o => ⟨w, ?_⟩⟩
      simp only [line, if_pos (show Λ.W.test k.1 (k.2.2 i) e i s w from o)]
      exact List.mem_cons_self ..
  · rename_i hm
    rw [if_neg hm]; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨rfl, ⟨rfl, List.Subset.refl _⟩, False.elim⟩

theorem tied_step (d : Λ.Fixed) (part : Fin ρ.N → Vectors ρ E → Game (Fin ρ.m → ZMod E.P)) (x n b) (t : Λ.Tied A d n b) :
    ∀ r ∈ (lawWith (Λ.low k) (Λ.replies A call (fun i _ v => (part i v).via (·.elim)) d x n) b).support,
      Λ.Tied A d r.1.2 r.2 := by
  intro r hr
  cases x with
  | sign i msg v words =>
    simp only [replies] at hr
    split at hr
    · obtain rfl := mem_lawWith_pure.1 hr; exact t
    rename_i hi
    split at hr
    · rw [mem_lawWith_seq] at hr
      obtain ⟨y, hy, hr⟩ := hr
      obtain ⟨y1, y2, y3⟩ := Λ.passes_low k _ _ _ _ y hy
      split at hr
      · rename_i ok
        rw [mem_lawWith_map] at hr
        obtain ⟨z, hz, rfl⟩ := hr
        rw [lawWith_closed, PMF.mem_support_map_iff] at hz
        obtain ⟨p, -, rfl⟩ := hz
        refine ⟨(t.grow y2).vouched, fun hv x hx => ?_, (t.grow y2).named⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · obtain ⟨e, he, o⟩ := Λ.honest_one A hv (y1 ▸ ok)
          exact ⟨e, he, _, fun m => hi ((Λ.held_iff A i).1 m), y3 e o⟩
        · exact (t.grow y2).took hv x hx
      · obtain rfl := mem_lawWith_pure.1 hr; exact t.grow y2
    · rw [mem_lawWith_map] at hr
      obtain ⟨z, hz, rfl⟩ := hr
      rw [lawWith_closed, PMF.mem_support_map_iff] at hz
      obtain ⟨p, -, rfl⟩ := hz
      exact ⟨t.vouched, t.took, t.named⟩
  | evaluate e d' mu =>
    simp only [replies] at hr
    split at hr
    · rw [mem_lawWith_map] at hr
      obtain ⟨z, hz, rfl⟩ := hr
      rw [low_call, PMF.mem_support_pure_iff] at hz
      subst hz
      refine ⟨fun x hx => ?_, t.took, t.named⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, List.mem_cons_self .., rfl⟩
      · obtain ⟨y, hy, e⟩ := t.vouched x hx; exact ⟨y, List.mem_cons_of_mem _ hy, e⟩
    · obtain rfl := mem_lawWith_pure.1 hr; exact t
  | accuse j e mu h w =>
    simp only [replies] at hr
    split at hr
    · rename_i hj
      rw [mem_lawWith_seq] at hr
      obtain ⟨z, hz, hr⟩ := hr
      rw [low_call, PMF.mem_support_pure_iff] at hz
      subst hz
      obtain rfl := mem_lawWith_pure.1 hr
      have g := t.grow (Λ.test_grows k e j (Λ.hash (Λ.named d), mu, h) w b)
      dsimp only
      split
      · rename_i ok
        refine ⟨g.vouched, g.took, fun e' he => ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · refine ⟨j, hj.1, mu, h, w, ?_, ok.2⟩
          simp only [line, if_pos (show Λ.W.test k.1 (k.2.2 j) e' j _ w from ok.1)]
          exact List.mem_cons_self ..
        · exact g.named e' he
      · exact g
    · obtain rfl := mem_lawWith_pure.1 hr; exact t
end Host

/-- The inputs of the hash that the search lists. -/
def listed (r : Λ.Outcome) : List (Hashed ρ E Λ.W.Entries) :=
  .ct r.data.ct :: Λ.named r.data :: r.notes.took.map (.vectors ·.2) ++
    r.notes.asked.flatMap fun x => [.ct x.1.ct, Λ.named x.1, .vectors (Λ.truth x.1 x.2)]
def Clashes (r : Λ.Outcome) : Prop := ∃ x ∈ Λ.listed r, ∃ y ∈ Λ.listed r, x.Apart ρ E y ∧ Λ.hash x = Λ.hash y
theorem same_data (r : Λ.Outcome) (c : ¬ Λ.Clashes r) {y} (hy : y ∈ r.notes.asked)
    (e : Λ.hash (Λ.named r.data) = Λ.hash (Λ.named y.1)) : Λ.truth y.1 = Λ.truth r.data := by
  have m (z) (hz : z ∈ [Hashed.ct y.1.ct, Λ.named y.1, .vectors (Λ.truth y.1 y.2)]) : z ∈ Λ.listed r :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨y, hy, hz⟩)
  have e1 : ¬ (Λ.named r.data).Apart ρ E (Λ.named y.1) := fun n => c ⟨_, by simp [listed], _, m _ (by simp), n, e⟩
  simp only [named, Hashed.Apart, not_not, Prod.mk.injEq] at e1
  obtain ⟨h1, h2, -, h5⟩ := e1
  have e2 : (Hashed.ct r.data.ct : Hashed ρ E Λ.W.Entries) = .ct y.1.ct :=
    by_contra fun n => c ⟨.ct r.data.ct, by simp [listed], .ct y.1.ct, m _ (by simp), n, h5⟩
  funext mu
  rw [truth, truth, h1, h2, Hashed.ct.inj e2]
theorem untrue_ends (r : Λ.Outcome) (b) (t : Λ.Tied A r.data r.notes b) (v : Λ.Premise A) (h : Λ.Untrue r) :
    Λ.Clashes r ∨ b.False A.bad A.held := by
  obtain ⟨x, hx, hne⟩ := h
  obtain ⟨e, h1, i, h2, w, h3⟩ := t.took v x hx
  refine or_iff_not_imp_left.2 fun c => ⟨_, h3, h1, h2, fun m => c ?_⟩
  obtain ⟨y, hy, s⟩ := t.vouched _ m
  simp only [string, Prod.mk.injEq] at s
  obtain ⟨s1, s2, s3⟩ := s
  have := Λ.same_data r c hy s1
  refine ⟨.vectors x.2, ?_, .vectors (Λ.truth y.1 y.2), ?_, fun q : _ = _ => hne ?_, s3⟩
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, hx, rfl⟩)))
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨y, hy, by simp⟩)
  · rw [Hashed.vectors.injEq] at q; rw [q, this, s2]
theorem misnamed_ends (r : Λ.Outcome) (b) (t : Λ.Tied A r.data r.notes b) (h : Λ.Misnamed A r) :
    Λ.Clashes r ∨ b.False A.bad A.held := by
  obtain ⟨e, he, h1⟩ := h
  obtain ⟨i, h2, mu, h, w, h3, hne⟩ := t.named e he
  refine or_iff_not_imp_left.2 fun c => ⟨_, h3, h1, h2, fun m => hne ?_⟩
  obtain ⟨y, hy, s⟩ := t.vouched _ m
  simp only [string, Prod.mk.injEq] at s
  obtain ⟨s1, s2, s3⟩ := s
  rw [s3, Λ.same_data r c hy s1, s2]

variable [Fintype K] [Nonempty K]
/-- The game with the book beside it. -/
def joint : Game (Λ.Outcome × Λ.W.Book) :=
  sample Λ.dealt >>= fun k => (Λ.played A (Λ.shown A k)).serve (Λ.booked k) ([], [])
theorem joint_fst : Prod.fst <$> Λ.joint A = Λ.run A := by
  simp only [joint, run]
  exact congrArg _ (funext fun k => fst_serve (Λ.plain k) (Λ.line k) _ _)
theorem joint_tied : ∀ r ∈ (law (Λ.joint A)).support, Λ.Tied A r.1.data r.1.notes r.2 := by
  intro r hr
  rw [joint, law_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨k, -, hr⟩ := hr
  rw [law_serve, played_eq, mem_lawWith_seq] at hr
  obtain ⟨u, hu, hr⟩ := hr
  rw [lawWith_closed, PMF.mem_support_map_iff] at hu
  obtain ⟨u, -, rfl⟩ := hu
  rw [after, mem_lawWith_seq] at hr
  obtain ⟨y, hy, hr⟩ := hr
  have t := lawWith_serve_inv (Inv := Λ.Tied A ⟨u.1.1, u.2.1, u.2.2.1, k.1, Λ.rest⟩)
    (Λ.tied_step A k _ fun i v => partialOn ρ E v (u.2.2.2 i)) _ (s := ⟨[], [], [], []⟩) (t := ([], []))
    ⟨by simp, by simp, by simp⟩ y hy
  rw [mem_lawWith_seq] at hr
  obtain ⟨z, hz, hr⟩ := hr
  rw [lawWith_closed, PMF.mem_support_map_iff] at hz
  obtain ⟨ok, -, rfl⟩ := hz
  obtain rfl := mem_lawWith_pure.1 hr
  exact t
theorem forged_joint : Λ.W.forged A.bad A.held (Λ.toVouchers A) =
    Env.closed.Pr ((fun r => r.2.False A.bad A.held) <$> Λ.joint A) := by
  rw [Vouchers.forged_eq, pr_closed, law_map, mean_map, joint, law_bind, law_sample, mean_bind, mean_lawWith_seq, dealt,
    Env.mean_law]
  refine congrArg _ (Eq.trans ?_ (mean_pure (fun _ => none) _).symm)
  refine congrArg _ (funext fun k => ?_)
  have e : (Λ.toVouchers A (Λ.W.shown (· ∈ A.bad) (· ∈ A.held) k.1)).serve (Λ.W.noting (Λ.W.answer k.1)) ([], []) =
      (fun r => ((), r.2)) <$> ((Λ.played A (Λ.shown A k.1)).serve (Λ.booked k.1) ([], [])).via (·.elim) := by
    rw [toVouchers, Common.serve_map, Common.serve_via, via_serve]
    refine congrArg (fun h => (fun r => ((), r.2)) <$> Prog.serve h _ _) (funext fun c => funext fun b => ?_)
    cases c <;> rfl
  rw [e, mean_lawWith_seq, mean_lawWith_map, lawWith_closed, mean_map]
  exact congrArg _ (funext fun a => mean_pure _ _)
theorem clash_run : Λ.clash A = Env.closed.Pr ((fun r =>
    let p := ((Λ.listed r ×ˢ Λ.listed r).find? fun p => p.1.Apart ρ E p.2 ∧ Λ.hash p.1 = Λ.hash p.2).getD (.ct r.data.ct, .ct r.data.ct)
    p.1 ≠ p.2 ∧ Λ.hash p.1 = Λ.hash p.2) <$> Λ.run A) := by
  simp only [clash, collision, toCollision, prog_bind_assoc, prog_pure_bind, prog_map_eq]; rfl
theorem clash_eq : Env.closed.Pr (Λ.Clashes <$> Λ.run A) ≤ Λ.clash A := by
  rw [clash_run]
  refine Env.pr_mono_map _ _ fun r _ ⟨x, hx, y, hy, h⟩ => ?_
  cases hf : (Λ.listed r ×ˢ Λ.listed r).find? fun p => p.1.Apart ρ E p.2 ∧ Λ.hash p.1 = Λ.hash p.2 with
  | none => exact absurd (decide_eq_true h) (List.find?_eq_none.1 hf (x, y) (List.pair_mem_product.2 ⟨hx, hy⟩))
  | some p =>
    have found := List.find?_some hf
    obtain ⟨a, e⟩ := of_decide_eq_true found
    refine ⟨fun c : p.1 = p.2 => ?_, e⟩
    rw [c] at a
    cases q : p.2 <;> rw [q] at a <;> exact a rfl
theorem event_le (ev : Λ.Outcome → Prop)
    (h : ∀ r b, Λ.Tied A r.data r.notes b → ev r → Λ.Clashes r ∨ b.False A.bad A.held) :
    Λ.chance A ev ≤ Λ.clash A + Λ.W.forged A.bad A.held (Λ.toVouchers A) := by
  have h1 := Env.pr_le_add_of_imp Env.closed (Λ.joint A) (A := fun r => ev r.1) (B := fun r => Λ.Clashes r.1)
    (C := fun r => r.2.False A.bad A.held) fun r hr => h r.1 r.2 (Λ.joint_tied A r hr)
  have h2 := Λ.clash_eq A
  rw [chance, forged_joint]
  rw [← joint_fst, ← comp_map] at h2 ⊢
  exact h1.trans (add_le_add h2 le_rfl)

end LowerBounds.Generic.Outside.Form
