import Seed.Proof.SessionDigestsBack
/-! # Outside Collide, a round on digests follows the simulator's round -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y]
  {c : Code w Dg} {z : w.Draws Y} {z' : Draws w Dg Y} {e : Spare w Dg Y} {L : Finset (In w Dg)} {J : Finset Dg}
  {σ : w.State} {σ' : State w Dg} {st : Dict w Dg} {π ρ : Pr}

/-- The tables of z' are those of z at the runs in L, and those of e elsewhere. -/
structure Agrees (c : Code w Dg) (L : Finset (In w Dg)) (z : w.Draws Y) (e : Spare w Dg Y) (z' : Draws w Dg Y) :
    Prop where
  hash : e.hash = z'.hash
  fresh : z'.freshSeed = z.freshSeed ∧ z'.freshTail = z.freshTail
  coins : z'.part = z.part ∧ z'.blind = z.blind
  known : ∀ r, .run r ∈ L → Tables z z' r ∧ z'.seed (z'.hash (.run r)) = z.seed r ∧ ∀ i hd, z'.weigh (z'.hash (.run
        r)) i hd =
    if Cut (p := p) r.1 hd then z.weigh r i (upHdr c z'.hash L r.1 (uncut (z'.hash (.run r)) hd))
    else e.weigh (z'.hash (.run r)) i hd
  other : ∀ δ, upRun z'.hash L δ = none → z'.key δ = e.key δ ∧ z'.pad δ = e.pad δ ∧ z'.stream δ = e.stream δ ∧
    z'.weigh δ = e.weigh δ ∧ z'.seed δ = e.seed δ
theorem cut_cut (s : S) (hd : F → Dg) : Cut (p := p) s (cut (p := p) s hd) := fun j => by
  unfold cut; split_ifs with h <;> simp [h]
theorem Agrees.weighs (ag : Agrees c L z e z') (hc : Clear z'.hash L J) {r : w.τ.Run} (hr : .run r ∈ L) (i : F) {hd}
    (hs : Shaped c z'.hash L J r.1 hd) : Weighs c z z' r i hd := by
  rw [Weighs, (ag.known r hr).2.2, if_pos (cut_cut _ _), upHdr_congr (h' := z'.hash) (L' := L)
    (hd' := dgHdr c z'.hash r.1 hd) fun j hj => ⟨by simp [uncut, cut, hj], rfl⟩, hs.up_dg hc]

/-- The book without the calls of H(pad; ·). -/
def bare (b : w.Book) : w.Book := { b with asked := ∅ }
def dgRec (c : Code w Dg) (h : In w Dg → Dg) (s : S) (D : w.Record) : Record w Dg :=
  (fun i => (D.1 i).map (dgD c h s), D.2)
structure Match (c : Code w Dg) (h : In w Dg → Dg) (L : Finset (In w Dg)) (σ' : State w Dg) (σ : w.State)
    (st : Dict w Dg) : Prop where
  book : σ'.book = bare σ.book
  mem : ∀ π, σ'.mem π = dgM c h (w.attempt π) (σ.mem π)
  log : σ'.log = σ.log.map fun a => (a.1, dgCtx c h a.2.1, dgB c h (w.attempt a.1) a.2.2)
  record : ∀ r, σ'.record r = (σ.record r).map (dgRec c h r.1)
  named : σ'.named = upRun h st.L
  asked : ∀ r, .run r ∈ L → ∀ y, (h (.run r), y) ∈ σ'.asked → (r, y) ∈ σ.book.asked
  fixed : ∀ t', (t', true) ∈ σ'.fixed → ∃ t, (t, true) ∈ σ.fixed ∧ t' = dgT h t ∧ .run t.run ∈ L

variable (sc : Scene c z'.hash z L J σ) (mt : Match c z'.hash L σ' σ st)
include sc mt
theorem log_iff {u} (hu : CtxOf z σ π u) {b} (hb : Reads z'.hash (w.attempt π) b) :
    (ρ, dgCtx c z'.hash u, b) ∈ σ'.log ↔ (ρ, u, upB c z'.hash L (w.attempt π) b) ∈ σ.log := by
  rw [mt.log, List.mem_map]
  refine ⟨fun ⟨⟨ρ', u', b'⟩, h1, h2⟩ => ?_, fun h1 => ⟨_, h1, ?_⟩⟩
  · obtain ⟨rfl, h3, rfl⟩ : ρ' = ρ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using h2
    obtain ⟨rfl, h4⟩ := sc.ctx_inj (sc.ctxOf h1) hu h3
    rw [← h4, sc.up_dg h1 fun t ht => by subst ht; exact hb]
    exact h1
  · rw [(sc.ctx_inj (sc.ctxOf h1) hu rfl).2, dg_upB sc.zero hb]
theorem counts_iff {j b} (hb : Reads z'.hash (w.attempt π) b) :
    Counts z' σ' π j b ↔ Frame.Counts z σ π j (upB c z'.hash L (w.attempt π) b) := by
  unfold Counts Frame.Counts Signed Frame.Signed
  rw [mt.mem, mt.book, context_dg (z := z) (sc.neat π)]
  simp only [log_iff sc mt ctxOf_context hb]
  rw [show (dgM c z'.hash (w.attempt π) (σ.mem π)).last = (σ.mem π).last from rfl]
  split_ifs
  · exact and_congr_right fun _ => or_congr_right (exists_congr fun ρ =>
      and_congr_right fun _ => and_congr_right fun _ => log_iff sc mt (.inl rfl) hb)
  · rfl
omit mt in
theorem counts_mem {j b} (h : Frame.Counts z σ π j b) : j ∈ p.committee (w.attempt π) := by
  unfold Frame.Counts at h
  split_ifs at h
  · exact h.1
  · obtain ⟨a, ha, -⟩ := h
    by_cases h2 : 2 ≤ (σ.mem π).rank
    · exact (((sc.inv.good π).joins h2).2.2 j a ha).1
    · rw [(sc.inv.good π).joins0 (by omega)] at ha; cases ha
omit sc in
theorem counts_mem' (sc : Scene c z'.hash z L J σ) {j b} (h : Counts z' σ' π j b) : j ∈ p.committee (w.attempt π) := by
  unfold Counts at h
  split_ifs at h
  · exact h.1
  · obtain ⟨a, ha, -⟩ := h
    rw [mt.mem] at ha
    by_cases h2 : 2 ≤ (σ.mem π).rank
    · exact (((sc.inv.good π).joins h2).2.2 j a ha).1
    · rw [show (dgM c z'.hash _ (σ.mem π)).joins = _ from (sc.inv.good π).joins0 (by omega)] at ha; cases ha

variable {x : Inbox p (τ w Dg)} {o : Option (Post p w.τ)} (hL : (note c z'.hash st (.round π x) o).L ⊆ L)
  (hJ : (note c z'.hash st (.round π x) o).J ⊆ J) (hi : IdsKnown z'.hash st.L st.J L)
include hL hJ hi
omit mt in
theorem up_named {j b a} (hj : j ∈ p.committee (w.attempt π)) (hx : x j = some (b, a))
    (hb : Reads z'.hash (w.attempt π) b) : upB c z'.hash st.L (w.attempt π) b = upB c z'.hash L (w.attempt π) b ∧
      ∀ δ ∈ names (w.attempt π) b, Known z'.hash L J δ := by
  have k : ∀ δ ∈ names (w.attempt π) b, Known z'.hash st.L (note c z'.hash st (.round π x) o).J δ := fun δ hδ =>
    known_named (x := .round π x) (mem_biUnion.2 ⟨j, hj, by rw [hx]; exact hδ⟩)
  exact ⟨upB_stable sc.clear (le_below.trans hL) hJ (fun a ha => ⟨(hi a ha).1.mono (Subset.refl _) subset_union_left,
    fun r h1 h2 j hj => ((hi a ha).2 r h1 h2 j hj).mono (Subset.refl _) subset_union_left⟩) hb k,
    fun δ hδ => (k δ hδ).mono (le_below.trans hL) hJ⟩
/-- The posts that count on digests are the images of those that count on objects. -/
theorem inbox_eq : (fun j => (x j).filter fun y => Counts z' σ' π j y.1 ∧ Parses z' (w.attempt π) y.1) =
    dgX c z'.hash (w.attempt π) fun j => (upX c z'.hash st.L (w.attempt π) x j).filter fun y =>
      Frame.Counts z σ π j y.1 := by
  funext j
  unfold dgX upX
  beta_reduce
  rcases hx : x j with _ | ⟨b, a⟩
  · rfl
  have hp : Parses z' (w.attempt π) b ↔ Reads z'.hash (w.attempt π) b := by
    cases b with
    | spread y => cases y <;> rfl
    | _ => rfl
  by_cases hb : Reads z'.hash (w.attempt π) b
  swap
  · simp [Option.filter_some, hp, hb]
  by_cases hj : j ∈ p.committee (w.attempt π)
  swap
  · have h1 : ¬ Counts z' σ' π j b := fun a => hj (counts_mem' mt sc a)
    have h2 : ¬ Frame.Counts z σ π j (upB c z'.hash st.L (w.attempt π) b) := fun a => hj (counts_mem sc a)
    simp [Option.filter_some, hb, h1, h2]
  have h3 := (up_named sc hL hJ hi hj hx hb).1
  by_cases h1 : Counts z' σ' π j b
  · simp [Option.filter_some, hp, hb, h1, h3, (counts_iff sc mt hb).1 h1, dg_upB sc.zero hb]
  · simp [Option.filter_some, hb, h1, h3, show ¬ _ from fun a => h1 ((counts_iff sc mt hb).2 a)]
omit mt in
theorem inbox_up {j b a} (hx : ((upX c z'.hash st.L (w.attempt π) x j).filter fun y => Frame.Counts z σ π j y.1) =
    some (b, a)) : j ∈ p.committee (w.attempt π) ∧ ∃ b', x j = some (b', a) ∧ Reads z'.hash (w.attempt π) b' ∧
      b = upB c z'.hash L (w.attempt π) b' ∧ ∀ δ ∈ names (w.attempt π) b', Known z'.hash L J δ := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hx
  have hj := counts_mem sc (of_decide_eq_true h2)
  obtain ⟨⟨b', a'⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨h5, h6⟩ := Option.filter_eq_some_iff.1 h3
  cases h4
  have := up_named sc hL hJ hi hj h5 (of_decide_eq_true h6)
  exact ⟨hj, b', h5, of_decide_eq_true h6, this.1, this.2⟩
omit mt in
theorem reflects (ag : Agrees c L z e z') (h2 : 2 ≤ (σ.mem π).rank) (hR : runAfter (st.R π) o = some (σ.run π)) :
    Reflects c z z' π (σ.mem π) fun j => (upX c z'.hash st.L (w.attempt π) x j).filter fun y =>
      Frame.Counts z σ π j y.1 := by
  have hr := ((sc.mem π).run h2).1
  have lo : low (runAfter (st.R π) o) (o.map (·.2.2)) (.round π x) ⊆ L :=
    (layer_sub (x := .round π x) (n := 0) (by omega)).trans hL
  refine ⟨sc.neat π, fun i d a u hx => ?_, fun i d v hd => ⟨ag.weighs sc.clear hr i ((sc.mem π).held i d v hd).1,
    fun j y a hx b id hy he => ?_, fun y a hx j hj r hr' κ hκ => ?_⟩, fun i y a u hx v hv => ?_⟩
  · obtain ⟨hi', b', h3, h4, h5, h6⟩ := inbox_up sc hL hJ hi hx
    cases b' <;> cases h5
    have hs := shaped_up (c := c) fun j hj => h6 _ (mem_image_of_mem _ hj)
    refine ⟨hs.zero (sc.zero _), ag.weighs sc.clear hr i hs, fun y hy => hs.test sc.clear (sc.point π) (lo ?_)⟩
    exact mem_union_left _ (mem_biUnion.2 ⟨i, hi', mem_union_left _ (by rw [h3, hy]; exact mem_insert_self _ _)⟩)
  · obtain ⟨-, b', -, -, h5, -⟩ := inbox_up sc hL hJ hi hx
    cases b' <;> cases h5
    obtain ⟨t, -, h7⟩ := Option.map_eq_some_iff.1 hy
    cases h7
    rw [dg_upId sc.zero] at he
    rw [he]
    exact up_inId sc.zero sc.clear hr ((sc.mem π).held i d v hd).1 ((sc.mem π).held i d v hd).2
  · obtain ⟨hi', b', h3, -, h5, -⟩ := inbox_up sc hL hJ hi hx
    cases b' <;> cases h5
    refine ((sc.mem π).held i d v hd).1.test sc.clear hj (lo (mem_union_right _ ?_))
    rw [hR]
    refine mem_insert_of_mem (mem_biUnion.2 ⟨i, hi', ?_⟩)
    rw [h3]
    exact mem_biUnion.2 ⟨j, hj, by simp [State.run, show y j = some r from hr', show (σ.mem π).joins j = some κ from
          hκ]⟩
  · obtain ⟨hi', b', h3, -, h5, -⟩ := inbox_up sc hL hJ hi hx
    cases b' with
    | spread y' =>
      rcases y' with _ | y' <;> cases h5
      have hin : .slice (some v) ∈ L := lo (mem_union_left _ (mem_biUnion.2 ⟨i, hi', mem_union_left _
        (by rw [h3, hv]; exact mem_insert_of_mem (mem_singleton_self _))⟩))
      rw [dg_upSl (sc.point π)]
      change _ ↔ _ = upSl c z'.hash L _ y'.1 _
      rw [upSl, if_pos (sc.point π)]
      refine ⟨fun a => by rw [← a, pick_eq sc.clear.1 (fun _ _ => In.slice.inj) hin]; rfl, fun a => ?_⟩
      rcases h8 : pick z'.hash L .slice (y'.1 (w.point π)) with _ | t <;> rw [h8] at a <;> cases a
      exact (pick_some h8).2
    | _ => cases h5
/-- A round on digests is the image of the simulator's round. -/
theorem out_dg (ag : Agrees c L z e z') (ht : Tame c z'.hash z (σ, st))
    (ho : o = (Frame.out z σ π (upX c z'.hash st.L (w.attempt π) x)).map (·.2))
    (hm : ∀ m y, Frame.out z σ π (upX c z'.hash st.L (w.attempt π) x) = some (m, y) → Covers c z'.hash z L J π m) :
    out z' σ' π x = dgOut c z'.hash (w.attempt π) (Frame.out z σ π (upX c z'.hash st.L (w.attempt π) x)) := by
  unfold out
  dsimp only
  rw [inbox_eq sc mt hL hJ hi, mt.mem, mt.book]
  revert ho hm
  unfold Frame.out
  by_cases h1 : p.party (w.attempt π) (w.point π) ∉ σ.book.corrupt ∧
    (π ∉ σ.book.wiped ∨ (σ.mem π).last = some .gather)
  swap
  · intro _ _
    rw [if_neg h1]
    exact if_neg h1
  rw [if_pos h1]
  intro ho hm
  refine (if_pos h1).trans (round_dg (if_congr Iff.rfl
    (Eq.trans ?_ ((congrArg (joinsIn _) (inbox_eq sc mt hL hJ hi)).trans joinsIn_dg)) rfl) (fun hl hd => ?_)
    (fun hk => ⟨(ag.known _ ((sc.mem π).run hk).1).1, reflects sc hL hJ hi ag hk ?_⟩) (sc.mem π).tally)
  · funext j
    unfold joinsIn
    beta_reduce
    rcases (x j).filter _ with _ | ⟨b, a⟩
    · rfl
    · cases b <;> rfl
  · obtain ⟨⟨m, y⟩, hd⟩ := Option.isSome_iff_exists.1 hd
    have cv := hm m y (by simp only [round, hl]; exact hd)
    rw [deal_dealM] at hd
    obtain ⟨-, hd⟩ := Option.ite_none_right_eq_some.1 hd
    cases hd
    have := cv.run le_rfl
    refine ⟨(ag.known _ this.1).1, ag.weighs sc.clear this.1 _ (shaped_plain (fun j hj => ?_) fun j hj => ?_)⟩
    · exact if_neg fun a => hj (mem_filter.1 (mem_of_mem_erase a)).1
    · rw [parts_eq]; exact this.2 j hj
  · have hR : st.R π = _ := ht.run π
    rw [ho]
    cases hr : round w.plan (w.env z π) (σ.mem π) _ with
    | none => exact hR.trans (if_pos hk)
    | some a =>
      rw [Option.map_some, runAfter_eq hR hr, if_pos (hk.trans (round_ext hr).1.rank), (round_ext hr).1.joins hk]
      rfl
end Seed.Session.Real
