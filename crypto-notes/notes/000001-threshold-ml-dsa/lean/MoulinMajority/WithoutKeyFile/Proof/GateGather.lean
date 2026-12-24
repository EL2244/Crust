import MoulinMajority.WithoutKeyFile.Proof.GateWp
open Common Moulin MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Road MoulinMajority.Linking.Keep
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {k : Kit G} {g : Fix'} {m m' : ByteBlame.CoordRuns G} {z z' : Road.St G} {l : Link G} {U : Finset (Party G)}

variable (k g) in
def Grants (p : ByteBlame.Coordinator G α) (m : ByteBlame.CoordRuns G) (z : Road.St G) (U : Finset (Party G)) (Q : α → ByteBlame.CoordRuns G → Road.St G → Finset (Party G) → Prop) : Prop :=
  Wq k g (p m) z U fun r => Q r.1 r.2
theorem Grants.mono {p : ByteBlame.Coordinator G α} {Q Q'} (h : Grants k g p m z U Q) (u : ∀ a m' z' U', Q a m' z' U' → Q' a m' z' U') :
    Grants k g p m z U Q' := Wq.mono h fun _ _ _ => u _ _ _ _
theorem Grants.bind {p : ByteBlame.Coordinator G α} {f : α → ByteBlame.Coordinator G β} {Q} (h : Grants k g p m z U fun a m' z' U' => Grants k g (f a) m' z' U' Q) :
    Grants k g (p >>= f) m z U Q := Wq.bind h
theorem Grants.hear {v : ByteBlame.View G} {Q} (h : ∀ a z', U ⊆ a.mute → Road.Free k g m.1 z z' → Q a m z' ∅) : Grants k g (ByteBlame.askCorrupt v) m z U Q := h
theorem Grants.gives {p : ByteBlame.Coordinator G α} {Q} (h : Grants k g p m z ∅ fun a m z _ => Q a m z) : Gives k g p m z Q := h
theorem Grants.each {n : ℕ} {f : Fin n → ByteBlame.Coordinator G α} (I : ByteBlame.CoordRuns G → Road.St G → Finset (Party G) → Prop) (Pre : Fin n → ByteBlame.CoordRuns G → Road.St G → Prop)
    (Post : Fin n → α → ByteBlame.CoordRuns G → Road.St G → Finset (Party G) → Prop)
    (turn : ∀ j m z U, I m z U → Pre j m z → Grants k g (f j) m z U fun y m' z' U' => I m' z' U' ∧ Post j y m' z' U' ∧
      ∀ j' ≠ j, (Pre j' m z → Pre j' m' z') ∧ ∀ y', Post j' y' m z U → Post j' y' m' z' U')
    (hI : I m z U) (hP : ∀ j, Pre j m z) :
    Grants k g (Common.each n f) m z U fun y m' z' U' => I m' z' U' ∧ ∀ j, Post j (y j) m' z' U' := by
  induction n generalizing m z U I with
  | zero => exact ⟨hI, fun j => j.elim0⟩
  | succ n ih =>
    refine Grants.bind ((turn 0 m z U hI (hP 0)).mono fun y m₁ z₁ U₁ h₁ => Grants.bind ?_)
    refine (ih (fun m z U => I m z U ∧ Post 0 y m z U) (fun j => Pre j.succ) (fun j => Post j.succ) (fun j m z U hI hP => ?_)
      ⟨h₁.1, h₁.2.1⟩ fun j => (h₁.2.2 _ (Fin.succ_ne_zero j)).1 (hP _)).mono fun v m₂ z₂ U₂ h₂ => ⟨h₂.1.1, fun j => ?_⟩
    · exact (turn j.succ m z U hI.1 hP).mono fun y' m' z' U' h => ⟨⟨h.1, (h.2.2 0 (Fin.succ_ne_zero j).symm).2 y hI.2⟩, h.2.1,
        fun j' e => h.2.2 j'.succ fun e' => e (Fin.succ_injective _ e')⟩
    · exact Fin.cases h₂.1.2 h₂.2 j
theorem Grants.visit {x : ByteMove G} {Q : Option Bytes × ℕ → ByteBlame.CoordRuns G → Road.St G → Finset (Party G) → Prop} (h : ∀ w z', Says k g x z w z' →
    Q (w, z.1.links.length) (m.1 ++ List.Ico z.1.links.length z'.1.links.length, m.2) z' U)
    (s : Q (none, z.1.links.length) (m.1 ++ List.Ico z.1.links.length z.1.links.length, m.2) z (U ∪ muted z.1 x)) :
    Grants k g (Road.visit x) m z U Q := by
  cases x <;> first | exact h none z ⟨rfl, rfl⟩ | exact ⟨fun w z' u => h w z' u, fun y e => by obtain rfl : y = none := e; exact s⟩
theorem Gives.visit {x : ByteMove G} {Q : Option Bytes × ℕ → ByteBlame.CoordRuns G → Road.St G → Prop} (h : ∀ w z', Says k g x z w z' ∨ w = none ∧ z' = z →
    Q (w, z.1.links.length) (m.1 ++ List.Ico z.1.links.length z'.1.links.length, m.2) z') : Gives k g (Road.visit x) m z Q :=
  Grants.visit (Q := fun a m z _ => Q a m z) (fun w z' u => h w z' (.inl u)) (h none z (.inr ⟨rfl, rfl⟩))
theorem mutes {c j} {L : Link G} (at' : z.1.links[c]? = some L) (s : L.party = j) (b : Batch L.task) :
    (∀ a e, j ∈ muted z.1 (.reply c a e)) ∧ j ∈ muted z.1 (.abort c) :=
  ⟨fun _ _ => mem_filter.2 ⟨mem_univ _, L, at', s, b.2⟩, mem_filter.2 ⟨mem_univ _, L, at', s, b.2⟩⟩
theorem yields_anyM' {ι : Type} {f : ι → ByteBlame.Coordinator G Bool} (P : ι → Prop) (l : List ι) (h : ∀ i, ∃ b, Yields k g (f i) z b ∧ (P i → b = false)) :
    ∃ v, Yields k g (l.anyM f) z v ∧ ((∀ i ∈ l, P i) → v = false) := by
  choose v hv using h
  exact ⟨_, yields_anyM l fun i => (hv i).1, fun e => List.any_eq_false.2 fun i m => by simp [(hv i).2 (e i m)]⟩
theorem yields_filterM' {ι : Type} {f : ι → ByteBlame.Coordinator G Bool} (P : ι → Prop) (l : List ι) (h : ∀ i, ∃ b, Yields k g (f i) z b ∧ (b = true → P i)) :
    ∃ v, Yields k g (l.filterM f) z v ∧ ∀ i ∈ v, i ∈ l ∧ P i := by
  choose v hv using h
  exact ⟨_, yields_filterM l fun i => (hv i).1, fun i m => ⟨(List.mem_filter.1 m).1, (hv i).2 (List.mem_filter.1 m).2⟩⟩
theorem yields_mapM' {ι : Type} {f : ι → ByteBlame.Coordinator G α} (l : List ι) (h : ∀ i, ∃ a, Yields k g (f i) z a) : ∃ v, Yields k g (l.mapM f) z v := by
  choose v hv using h
  exact ⟨_, yields_mapM l hv⟩
variable (F : Road.Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z)
include F ok law hz
theorem gather_rule {v : ByteBlame.View G} {opens : Bool} {x : Party G → ByteMove G} (new : Bool) (c : Party G → List ℕ) (I : Road.St G → Prop)
    (Pre : Party G → Road.St G → Prop) (Post : Party G → Option Bytes → ℕ → Road.St G → Prop)
    (own : ∀ j ∈ l.task.parties \ G.corrupt, (∀ e ∈ c j, e ∈ m.1 ∧ e < z.1.links.length) ∧ (∀ e, Holds [e] (x j) → e ∈ c j) ∧
      ∀ j' ∈ l.task.parties \ G.corrupt, j' ≠ j → ∀ e ∈ c j', e ∉ c j)
    (pre : ∀ j ∈ l.task.parties \ G.corrupt, Road.Keeps k g (c j) (Pre j))
    (post : ∀ j ∈ l.task.parties \ G.corrupt, ∀ w e, Road.Keeps k g (if new ∧ w.isSome then e :: c j else c j) (Post j w e))
    (turn : ∀ j ∈ l.task.parties \ G.corrupt, ∀ z₁ w z₂, Good k g z₁ → Good k g z₂ → Grown g z z₁ → Grown g z₁ z₂ → I z₁ → Pre j z₁ → Says k g (x j) z₁ w z₂ →
      I z₂ ∧ Post j w z₁.1.links.length z₂ ∧ (new → w.isSome → z₁.1.links.length < z₂.1.links.length))
    (seat : ∀ j ∈ l.task.parties \ G.corrupt, ∀ z₁, Pre j z₁ → opens ∨ j ∈ muted z₁.1 (x j)) (hI : I z) (hP : ∀ j ∈ l.task.parties \ G.corrupt, Pre j z) :
    Gives k g (ByteBlame.gather l v opens x) m z fun y m' z' => Le m m' ∧ Good k g z' ∧ Grown g z z' ∧
      (∀ e ∈ m.1, (∀ j ∈ l.task.parties \ G.corrupt, ¬ Holds [e] (x j)) → Spared e z z') ∧ ∃ said, Road.Heard l.task opens y.1 said m' ∧
      ∀ j ∈ l.task.parties \ G.corrupt, (said j = none ∧ j ∈ m'.2 ∧ Pre j z' ∨ Post j (said j) (y.2 j) z') ∧ (new → (said j).isSome → y.2 j ∈ m'.1) := by
  let Far (e : ℕ) : Prop := e ∈ m.1 ∧ ∀ j ∈ l.task.parties \ G.corrupt, ¬ Holds [e] (x j)
  refine Grants.gives (Grants.bind ((Grants.each (f := fun j => if j ∈ l.task.parties \ G.corrupt then Road.visit (x j) else pure (none, 0))
    (fun m₁ z₁ _ => (m.1 ⊆ m₁.1 ∧ m₁.2 = m.2) ∧ Good k g z₁ ∧ Grown g z z₁ ∧ I z₁ ∧ ∀ e, Far e → Spared e z z₁)
    (fun j _ z₁ => j ∈ l.task.parties \ G.corrupt → Pre j z₁)
    (fun j y m₁ z₁ U => if j ∈ l.task.parties \ G.corrupt then (y.1 = none ∧ (opens ∨ j ∈ U) ∧ Pre j z₁ ∨ Post j y.1 y.2 z₁) ∧
      (new → y.1.isSome → y.2 ∈ m₁.1 ∧ z.1.links.length ≤ y.2) else y.1 = none)
    (fun j m₁ z₁ U ⟨le, g₁, gr, i₁, far⟩ p₁ => ?_)
    ⟨⟨fun _ h => h, rfl⟩, hz, .refl _, hI, fun _ _ l u => ⟨u, by rcases l.runBelow with e | e <;> rfl⟩⟩ fun j => hP j).mono
    fun y m₁ z₁ U ⟨⟨le, g₁, gr, _, far⟩, hp⟩ => Grants.bind (Grants.hear fun a z₂ mu hf => ?_)))
  · split_ifs with hj
    swap
    · exact ⟨⟨le, g₁, gr, i₁, far⟩, rfl, fun _ _ => ⟨id, fun _ => id⟩⟩
    refine Grants.visit (fun w z₂ u => ?_) ⟨⟨⟨List.Subset.trans le.1 (List.subset_append_left ..), le.2⟩, g₁, gr, i₁, far⟩,
      ⟨.inl ⟨rfl, (seat j hj z₁ (p₁ hj)).imp_right (mem_union_right _), p₁ hj⟩, nofun⟩, fun j' _ => ⟨id, fun y' p => ?_⟩⟩
    swap
    · split_ifs at p ⊢
      exacts [⟨p.1.imp_left fun u => ⟨u.1, u.2.1.imp_right (mem_union_left _), u.2.2⟩,
        fun n s => ⟨List.mem_append_left _ (p.2 n s).1, (p.2 n s).2⟩⟩, p]
    obtain ⟨g₂, gr₂, sp⟩ := says_frame F ok law g₁ u
    obtain ⟨a, b, d⟩ := turn j hj z₁ w z₂ g₁ g₂ gr gr₂ i₁ (p₁ hj) u
    have keep (j') (h' : j' ∈ l.task.parties \ G.corrupt) (ne : j' ≠ j) : Pre j' z₁ → Pre j' z₂ :=
      pre j' h' _ _ g₁ gr₂ fun e he => sp e fun u => (own j hj).2.2 j' h' ne e he ((own j hj).2.1 e u)
    refine ⟨⟨⟨List.Subset.trans le.1 (List.subset_append_left ..), le.2⟩, g₂, gr.trans gr₂, a, fun e h => (far e h).trans (sp e (h.2 j hj))⟩,
      ⟨.inr b, fun n s => ⟨List.mem_append_right _ (List.Ico.mem.2 ⟨le_rfl, d n s⟩), gr.links⟩⟩, fun j' ne => ⟨fun p h' =>
        keep j' h' ne (p h'), fun y' p => ?_⟩⟩
    split_ifs at p ⊢ with h'
    · refine ⟨p.1.imp (fun u => ⟨u.1, u.2.1, keep j' h' ne u.2.2⟩) (post j' h' _ _ _ _ g₁ gr₂ fun e he => sp e fun u => ?_),
        fun n s => ⟨List.mem_append_left _ (p.2 n s).1, (p.2 n s).2⟩⟩
      have := (own j hj).2.1 e u
      split_ifs at he with q
      · rcases List.mem_cons.1 he with rfl | he
        exacts [absurd ((own j hj).1 _ this).2 (not_lt.2 (p.2 q.1 q.2).2), (own j hj).2.2 j' h' ne e he this]
      · exact (own j hj).2.2 j' h' ne e he this
    · exact p
  · obtain ⟨g₂, gr₂, sp⟩ := Road.free_frame F ok law g₁ hf
    refine ⟨⟨le.1, fun j h => mem_union_left _ (mem_union_left _ (le.2 ▸ h))⟩, g₂, gr.trans gr₂,
      fun e he h => (far e ⟨he, h⟩).trans (sp e (le.1 he)), fun j => (y j).1, fun j hj => ⟨?_, fun o n => ?_⟩, fun j hj => ?_⟩
    · by_cases h1 : j ∈ a.mute
      · exact .inl ⟨if_pos h1, mem_union_left _ (mem_union_right _ h1)⟩
      by_cases h2 : j ∈ G.corrupt
      exacts [.inr (.inl h2), .inr (.inr ((if_neg h1).trans (if_neg h2)))]
    · exact mem_union_right _ (mem_filter.2 ⟨hj, o, n⟩)
    · have p := hp j; rw [if_pos hj] at p
      refine ⟨p.1.imp (fun u => ⟨u.1, u.2.1.elim (fun o => mem_union_right _ (mem_filter.2 ⟨(mem_sdiff.1 hj).1, o, u.1⟩))
        fun o => mem_union_left _ (mem_union_right _ (mu o)), pre j hj _ _ g₁ gr₂ (fun e he => sp e (le.1 ((own j hj).1 e he).1)) u.2.2⟩)
        (post j hj _ _ _ _ g₁ gr₂ fun e he => sp e ?_), fun n s => (p.2 n s).1⟩
      split_ifs at he with q
      · rcases List.mem_cons.1 he with rfl | he
        exacts [(p.2 q.1 q.2).1, le.1 ((own j hj).1 e he).1]
      · exact le.1 ((own j hj).1 e he).1
theorem taking_yields (b : Batch l.task) (v : ByteBlame.View G) : Yields k g (taking l v) z
    (next g l (cutOf l v) v.common, heardAs g l (cutOf l v) v.common noWires, cutOf l v) := by
  have tr := b.old.tries
  unfold taking
  by_cases h0 : l.n = 0
  · rw [if_pos h0]
    refine (yields_hash F ok law hz _ _).bind ((yields_hash F ok law hz _ _).bind ?_)
    simp only [h0, zero_add, OfNat.one_ne_ofNat, if_false]
    refine (yields_pure _).bind ((yields_pure _).of_eq ?_)
    simp [next, heardAs, Road.took, h0, b.news, cutOf, noWires]
  · rw [if_neg h0]
    refine (yields_pure _).bind ((yields_hash F ok law hz _ _).bind ?_)
    by_cases h3 : l.n + 1 = 3
    · rw [if_pos h3]
      refine (yields_g F ok law hz _).bind ((yields_pure _).of_eq ?_)
      simp [next, heardAs, Road.took, h0, h3, tr, cutOf, noWires, seen_audit]
    · rw [if_neg h3]
      refine (yields_pure _).bind ((yields_pure _).of_eq ?_)
      simp [next, heardAs, Road.took, h0, h3, cutOf, noWires]
variable {h : ByteBlame.RoundLog G} {i : Party G}
theorem fails_yields (seeds : List (ℕ × Bytes)) : ∃ v, Yields k g (h.fails l i seeds) z v ∧ ((∀ p ∈ seeds,
    (seen g (sh z.2) "seed" [p.2, nonceAt h i, le 2 (l.task.number i), le 2 p.1]).read 0 192 = (h.octets 0 i).getD p.1 []) → v = false) := by
  unfold RoundLog.fails
  refine yields_anyM' _ _ fun ⟨c, x⟩ => ⟨_, (yields_g F ok law hz _).bind (yields_pure _), fun e => ?_⟩
  exact decide_eq_false (not_not.2 e)
theorem dithers_yields (x : Bytes × ℕ) : Yields k g (dithers l i x.2 x.1) z (dithAt g (sh z.2) l i x) := by
  unfold dithers dithAt; split_ifs
  exacts [yields_pure _, (yields_each fun _ => yields_g F ok law hz _).map _]
theorem arc_yields (key a b) : Yields k g (arcCode l key a b) z (arcAt g (sh z.2) l key a b) := by
  have y1 (u q) : Yields k g ((l.streamId a b u q).input.elim (pure 0) fun y => gAt y.1 (key :: y.2)) z (oneAt g (sh z.2) l key a b u q) := by
    unfold oneAt
    rcases e : (l.streamId a b u q).input with _ | y
    exacts [yields_pure _, yields_g F ok law hz _ (spot_label e).1]
  have idx (u : Use) : uses.idxOf u < uses.length := List.idxOf_lt_length_of_mem (by simp [uses])
  unfold arcCode
  refine (Yields.map _ (yields_mapM (v := arcAt g (sh z.2) l key a b) _ fun u => ?_)).of_eq (funext fun u => ?_)
  · unfold arcAt
    exact ((y1 u false).map fun (s s' : Stream) (n : Fin (2 ^ 21)) => ((s.draw Moulin.P n : Fp), (s'.draw q n : Fq))).seq (y1 u true)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (idx u), List.getElem_idxOf, Option.map_some,
    Option.getD_some]
theorem own_yields (seeds : List Bytes) (keys : Party G → Bytes) : ∃ o, Yields k g (h.own l i seeds keys) z o ∧ ∀ (B : Link G) own n,
    B.task = l.task → B.party = i → B.sid = l.sid → B.ditherSalt = l.ditherSalt → l.ditherSalt ≠ [] → (i ∈ l.task.rounders → B.seeds.length = l.task.candidates) →
    List.Forall₂ (Shows (sh z.2)) B.seeds seeds → (∀ j ∈ l.task.partners i, Shows (sh z.2) (B.runs j) (keys j)) →
    Arcs g (sh z.2) B own.1.named → Diths g (sh z.2) B own.2 →
    (∀ b j e, Filled l.task i n b j e → own.1.received b j e = handedAt l.task h i b j e) → Has l.task i n own o := by
  rw [own_eq]
  refine ⟨_, (yields_mapM (v := fun j => (j, arcAt g (sh z.2) l (keys j) i j, arcAt g (sh z.2) l (keys j) j i)) _ fun j =>
    ((arc_yields F ok law hz (keys j) i j).map fun x y : PairStreams => (j, x, y)).seq (arc_yields F ok law hz (keys j) j i)).bind
    ((yields_mapM (v := dithAt g (sh z.2) l i) _ (dithers_yields F ok law hz)).bind (yields_pure _)), ?_⟩
  intro B own n e1 e2 e3 e4 nu len sd ky arcs dith hand
  refine ⟨fun j hj x hx u hu => ?_, hand, fun _ c hc r => ?_⟩
  · obtain ⟨a, a1, a2, a3⟩ := arcs j (by rwa [e1, e2])
    cases a1.symm.trans hx
    have arc {a b : Party G} {A : PairStreams} (w : Arced g (sh z.2) B (B.runs j) a b A) : A u = arcAt g (sh z.2) l (keys j) a b u := by
      have at' (q : Bool) {v} (x : (B.streamId a b u q).input.elim (v = 0) fun y => Stands g (sh z.2) (B.runs j) y.1 y.2 v) :
          oneAt g (sh z.2) l (keys j) a b u q = v := by
        unfold oneAt
        rw [show B.streamId a b u q = l.streamId a b u q by rw [Link.streamId, Link.streamId, e1]] at x
        revert x
        rcases e : (l.streamId a b u q).input with _ | y
        exacts [Eq.symm, fun x => F.seenOf G g _ _ _ _ _ _ hz.2.2 (ky j hj) x (spot_label e).2]
      obtain ⟨v, v1, v2⟩ := w u hu false; obtain ⟨v', v1', v2'⟩ := w u hu true
      funext n
      rw [arcAt, at' _ v1, at' _ v1']
      exact Prod.ext (v2 n) (v2' n)
    rw [e2] at a2 a3
    simp only [lookup_map _ hj, Option.getD_some]
    exact ⟨arc a2, arc a3⟩
  · have lt : c < B.seeds.length := len r ▸ hc
    obtain ⟨v, v1, v2⟩ := dith c lt
    have lt' : c < seeds.length := sd.length_eq ▸ lt
    have sc := getD_of_forall₂ sd lt 0 []
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem lt', Option.map_some,
      Option.getD_some, zero_add, dithAt, if_neg nu] at sc ⊢
    rw [v1, e1]
    refine congrArg (fun x => ditherOf l.task.roundingRow (nth x)) (funext fun n => ?_)
    exact (F.seenOf G g _ _ _ _ _ _ hz.2.2 sc (by have := v2 n; simp only [Link.dither, e1, e2, e3, e4, List.getD_eq_getElem?_getD] at this; exact this) (by decide)).symm
omit F law hz
variable {w said : Party G → Option Bytes} {fits : Party G → Bytes → Prop} {opens : Bool}
theorem taken_right {S} (b : Batch l.task) (ov : Over l.task S) (h : Road.Heard l.task opens w said m) (hs : ∀ j ∈ l.task.parties \ G.corrupt, (said j = none ∧ j ∈ m.2) ∨
    Road.Blames l.task j (said j) S ∨ ∃ d, said j = some d ∧ d.length ≠ 1 ∧ fits j d) : Right l.task (ByteBlame.sortMessages l w fits (S.sort (· ≤ ·))) m S := by
  have up {j} (hj : j ∈ l.task.partyList) : j ∈ S.sort (· ≤ ·) := (mem_sort _).2 (ov.1 (mem_olds.1 hj))
  refine ⟨fun j hj => ?_, pairs_right ok b ov h fun j hj d e => ?_, ⟨(sort_nodup ..).filter _, fun j hj => ?_⟩, nofun⟩
  · obtain ⟨hj, u⟩ := List.mem_filter.1 hj
    obtain ⟨d, hd, u1, u2⟩ := of_decide_eq_true u
    refine ⟨up hj, by_contra fun n => ?_⟩
    rcases (h j (mem_olds.1 hj)).1 with u | u | u
    · rw [u.1] at hd; cases hd
    · exact n u
    have hd' : said j = some d := u.symm.trans hd
    rcases hs j (mem_sdiff.2 ⟨mem_olds.1 hj, n⟩) with v | ⟨i, m1, e⟩ | ⟨d', e, -, v⟩
    · rw [v.1] at hd'; cases hd'
    · have m2 := mem_erase.1 (mem_inter.1 m1).1
      refine List.find?_eq_none.1 u1 i ((List.Nodup.mem_erase_iff (sort_nodup ..)).2 ⟨m2.1, (mem_sort _).2 m2.2⟩) ?_
      simpa using Option.some.inj (hd'.symm.trans e)
    · cases hd'.symm.trans e; exact u2 v
  · rcases hs j hj with v | v | ⟨d', e', v, -⟩
    · rw [v.1] at e; cases e
    · exact .inl (e ▸ v)
    · cases e.symm.trans e'; exact .inr v
  · obtain ⟨hj, u⟩ := List.mem_filter.1 hj
    have u := of_decide_eq_true u
    refine ⟨up hj, by_contra fun n => ?_⟩
    rw [mem_union, not_or] at n
    rcases (h j (mem_olds.1 hj)).1 with v | v | v
    · exact n.2 v.2
    · exact n.1 v
    rcases hs j (mem_sdiff.2 ⟨mem_olds.1 hj, n.1⟩) with v' | ⟨i, -, e⟩ | ⟨d', e, -⟩
    · exact n.2 v'.2
    all_goals rw [← v, u] at e; cases e
end MoulinMajority.WithoutKeyFile.Gate
