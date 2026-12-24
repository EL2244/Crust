import ExactSeeds.SlotBatch.Proof.Joined.WholePlan
import ExactSeeds.SlotBatch.Proof.Joined.RelabelReads
import ExactSeeds.SlotRuns.Proof.BoxHopFront
/-! # A party reads in a run only the labels that it asks for -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.Single
open Classical Finset Function Common Setup Suite
open SlotRuns SlotRuns.Engine
open Label (check_lt holds_lt)

variable {Γ : Profile} {G : Engine Γ} {u : G.Sight} {j : G.H} {t t' : G.Streams}

/-- Two lists of streams agree on all that party `j` reads on the view `u`. -/
structure Close (j : G.H) (u : G.Sight) (t t' : G.Streams) : Prop where
  pad : ∀ l, l ≠ j → t.pad (u.round + 1 : ℕ) u.g s(j, l) = t'.pad (u.round + 1 : ℕ) u.g s(j, l)
  verdict : ∀ v l, l ≠ j → t.verdict u.g v s(j, l) = t'.verdict u.g v s(j, l)
  out : ∀ v, v ≠ j → t.mac u.g j v = t'.mac u.g j v
  into : ∀ l, l ≠ j → t.mac u.g l j = t'.mac u.g l j
  cover : ∀ B ∈ G.family, j ∈ B → t.cover (u.round + 1 : ℕ) u.g B = t'.cover (u.round + 1 : ℕ) u.g B
  mask : ∀ a < u.req.attempts.length, ∀ U, j ∉ U.1 → t.mask (u.seen a).tag U = t'.mask (u.seen a).tag U
  blind : ∀ a < u.req.attempts.length, ∀ U, j ∉ U.1 → t.blind (u.seen a).tag U = t'.blind (u.seen a).tag U

theorem drawn_congr {R : Type} [CommRing R] (π : SeedEngine.Points G.H R) (x : R) {p p' : SeedEngine.Sets G.H Γ.f → R}
    (e : ∀ U, j ∉ U.1 → p U = p' U) : Engine.drawn π x (some j) p = Engine.drawn π x (some j) p' := by
  simp only [Engine.drawn, SeedEngine.Points.point]
  exact sum_congr rfl fun U hU => by rw [e U (by simpa using hU)]
variable {A : Mat} {t₀ : Vec 6 Fq} {w : G.Wires}
theorem Close.hand (c : Close j u t t') {a : ℕ} (l : a < u.req.attempts.length) :
    hand w t (u.seen a).tag (some j) = hand w t' (u.seen a).tag (some j) :=
  funext fun _ => congrArg _ (funext fun _ => drawn_congr _ _ fun U hU => by rw [c.mask a l U hU])
theorem Close.toward (c : Close j u t t') (v : G.H) : toward A t₀ w t u v j = toward A t₀ w t' u v j := by
  funext r
  have s : sealing t u univ v j r = sealing t' u univ v j r :=
    sum_congr rfl fun l hl => by rw [c.verdict v l (ne_of_mem_erase (mem_inter.1 hl).1)]
  simp only [Engine.toward, s]
  rcases q : u.check t₀ with _ | ⟨k, a⟩
  · simp only [Option.map_none]
  · have b (x i) : Engine.drawn (G.ptsK r) x (some j) (fun U => t.blind (u.seen a).tag U (position k) v r i) =
        Engine.drawn (G.ptsK r) x (some j) fun U => t'.blind (u.seen a).tag U (position k) v r i :=
      drawn_congr _ _ fun U hU => by rw [c.blind a (check_lt q) U hU]
    simp only [Option.map_some, blinded, b, c.hand (check_lt q)]
theorem Close.packet (c : Close j u t t') : packet A t₀ w t u j = packet A t₀ w t' u j := by
  funext r n
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun x hx => congrArg _ ?_))
    (sum_congr rfl fun B hB => ?_)
  · beta_reduce
    rw [c.hand (holds_lt (mem_filter.1 (mem_filter.1 (mem_filter.1 hx).1).1).2.1)]
  · simp only [mem_filter] at hB
    beta_reduce
    rw [c.cover B hB.1.1 hB.2]
theorem Close.message (c : Close j u t t') : message A t₀ w t u j = message A t₀ w t' u j := by
  refine Prod.ext (funext₂ fun a x => ?_) (Prod.ext (funext fun v => if_congr Iff.rfl (c.toward v) rfl)
    (funext₂ fun r n => if_congr Iff.rfl (congrFun₂ c.packet r n) rfl))
  simp only [Engine.message]
  split_ifs with o
  · have q : u.Holds t₀ a x := by
      by_contra q
      have o := o.1
      unfold Sight.senders at o
      rw [if_neg q] at o
      exact notMem_empty _ o
    have s : padding t₀ t u univ j a x = padding t₀ t' u univ j a x :=
      sum_congr rfl fun l hl => by rw [c.pad l (ne_of_mem_erase (mem_inter.1 hl).1)]
    simp only [weighted, s, c.hand (holds_lt q)]
  · rfl

/-! ## What a party gathers -/

theorem foldl_update {L : Type} {V : L → Type} (val : (l : L) → V l) {l : L} :
    ∀ (s : List L) (t : (l : L) → V l), (l ∈ s ∨ t l = val l) → s.foldl (fun t l => update t l (val l)) t l = val l
  | [], _, h => h.resolve_left List.not_mem_nil
  | a :: s, t, h => foldl_update val s _ <| by
    by_cases e : l = a
    · subst e; exact .inr (update_self ..)
    · exact h.imp (fun h => (List.mem_cons.1 h).resolve_left e) fun h => (update_of_ne e _ _).trans h
theorem foldlM_pure {Q α β : Type} {R : Q → Type} (f : β → α → β) :
    ∀ (s : List α) (b : β), s.foldlM (fun b a => (pure (f b a) : Prog Q R β)) b = pure (s.foldl f b)
  | [], _ => rfl
  | a :: s, b => foldlM_pure f s (f b a)
variable {J : Setup Γ G}
/-- The streams that a party builds from the values `val`. -/
def got (val : (l : Use G) → l.Ans) (st : J.State) (i : G.H) (u : G.Sight) : G.Streams :=
  labelled (st.party i).books (Use.table ((univ.filter (Use.Wanted (st.party i).books i u)).toList.foldl
    (fun t l => update t l (val l)) (Classical.arbitrary _)))
theorem gathers_via {S : Suite Γ G} {kid : S.Kid} {Q : Type} {R : Q → Type} {g : (c : Needs kid) → Prog Q R c.Ans}
    {val : (l : Use G) → l.Ans} (e : ∀ i l, g (.inr (i, l)) = pure (val l)) (st : kid.J.State) (i u) :
    (gathers kid st i u).via g = pure (got val st i u) := by
  simp only [gathers, via_map, SlotRuns.Proof.Hop.via_foldlM, via_call, e, map_pure, foldlM_pure]
  rfl
theorem close_got {val : (l : Use G) → l.Ans} {st : J.State} {T : G.Streams}
    (e : ∀ l, Use.Wanted (st.party j).books j u l → val l = valuesOf T l) :
    Close j u (got val st j u) (labelled (st.party j).books T) := by
  have read (l) (h : Use.Wanted (st.party j).books j u l) : (univ.filter (Use.Wanted (st.party j).books j u)).toList.foldl
      (fun t l => update t l (val l)) (Classical.arbitrary _) l = valuesOf T l :=
    (foldl_update val _ _ (.inl (mem_toList.2 (mem_filter.2 ⟨mem_univ _, h⟩)))).trans (e l h)
  have pair {l} (h : l ≠ j) : j ∈ s(j, l) ∧ ¬ s(j, l).IsDiag := ⟨Sym2.mem_mk_left _ _, fun d => h (Sym2.mk_isDiag_iff.1 d).symm⟩
  let name (g : G.Dg) : G.Dg := ((byDigest (st.party j).books g).bind ((st.party j).books[·]?)).elim g (J.digest ·.rid)
  exact ⟨fun l h => read (.pad _ _ _) ⟨(pair h).1, (pair h).2, rfl, rfl⟩, fun v l h => read (.verdict _ v _) ⟨(pair h).1, (pair h).2, rfl⟩,
    fun v h => read (.mac _ j v) ⟨.inl rfl, h.symm, rfl⟩, fun l h => read (.mac _ l j) ⟨.inr rfl, h, rfl⟩,
    fun B b h => read (.cover _ _ B) ⟨h, b, rfl, rfl⟩,
    fun a l U h => congrArg Prod.fst (read (.seed (name (u.seen a).tag.1, (u.seen a).tag.2) U) ⟨h, a, l, rfl, rfl⟩),
    fun a l U h => congrArg Prod.snd (read (.seed (name (u.seen a).tag.1, (u.seen a).tag.2) U) ⟨h, a, l, rfl, rfl⟩)⟩
/-- The value of a label: hidden ones from `O`, and known ones from `k`. -/
def valueAt (C : Finset G.H) (O : (l : Use G) → l.Ans) (k : G.Streams) (l : Use G) : l.Ans := if Quiet C l then O l else valuesOf k l
theorem valueAt_mix {C : Finset G.H} {O k} {books : List J.Book} {l : Use G} (h : Use.Wanted books j u l) :
    valueAt C O k l = valuesOf ((Use.table O).mix C k) l := by
  cases l with
  | seed x U =>
    by_cases e : U = G.plus
    · subst e; simp [valueAt, Quiet, Use.key, valuesOf, Streams.mix, Use.table]
    · simp [valueAt, Quiet, Use.key, valuesOf, Streams.mix, Use.table, e]
  | pad r g a => simp [valueAt, Quiet, Use.key, valuesOf, Streams.mix, Use.table, h.2.1]
  | verdict g v a => simp [valueAt, Quiet, Use.key, valuesOf, Streams.mix, Use.table, h.2.1]
  | mac g l v => simp [valueAt, Quiet, Use.key, valuesOf, Streams.mix, Use.table, h.2.1]
  | cover r g B => simp [valueAt, Quiet, Use.key, valuesOf, Streams.mix, Use.table, h.2.1]
/-- Values by label and streams are the same data. -/
def tableEquiv : ((l : Use G) → l.Ans) ≃ G.Streams where
  toFun := Use.table
  invFun := valuesOf
  left_inv _ := funext fun l => by cases l <;> rfl
  right_inv _ := rfl
end ExactSeeds.SlotBatch.Joined.Proof.Whole.Single
