import Rime.Mldsa87.Proof.Stamped.FlatSim
open Common Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α β : Type}
attribute [local irreducible] accept narrow low bare outer shareOf
abbrev Signs (ρ : Row) (W : World ρ.n) := List (Fin ρ.n × Tok ρ W × Batch ρ × Content ρ)
variable (G : Group (Gs ρ W))
def digitsB (g : Table ρ W) (e : Content ρ) (k : Fin ρ.K) : Digits ρ := g (.s (.digits e.D e.mu k))
def offsetsB (g : Table ρ W) (e : Content ρ) (k : Fin ρ.K) : Offsets := g (.s (.offset e.D e.mu k))
def Picked (K : Kept ρ W) (T : Tb ρ W) (c : Batch ρ) (e : Content ρ) (p : Fin ρ.K → Option Pick) (X : Dig) : Prop :=
  (Low.s (.challenges e.ct (cts p)), X) ∈ K.log ∧ ∀ g : Table ρ W, Agrees T g → p = picksAt g.f G.A c.total e.mu (digitsB g e) (offsetsB g e)
def Named (K : Kept ρ W) (T : Tb ρ W) (a : Dig × Fin ρ.K) (lab : Dig) (H : Finset (Fin ρ.n)) : Prop := ∃ i t c e p X,
  (i, t, c, e) ∈ K.signed ∧ e.ct = a.1 ∧ H = t.S.1 \ W.C ∧ Picked G K T c e p X ∧ (Low.s (.mask X a.2), lab) ∈ K.log
def Known (K : Kept ρ W) (T : Tb ρ W) (σ : Sent ρ) : Prop :=
  Clean K.book ∧ ∃ Λ, Tie T σ Λ ∧ ∀ a lab H, Λ a = some (lab, H) → Named G K T a lab H
def Who (l : Signs ρ W) (i : Fin ρ.n) (ct : Dig) : Prop := ∃ t c e, (i, t, c, e) ∈ l ∧ e.ct = ct
variable {G} {K K' : Kept ρ W} {T T' : Tb ρ W} {σ : Sent ρ}
theorem Picked.mono {c e p X} (h : Picked G K T c e p X) (l : K.log ⊆ K'.log) (x : Common.Ext T T') : Picked G K' T' c e p X :=
  ⟨l h.1, fun g a => h.2 g (x.agrees a)⟩
theorem Named.mono {a lab H} (h : Named G K T a lab H) (s : K.signed ⊆ K'.signed) (l : K.log ⊆ K'.log) (x : Common.Ext T T') :
    Named G K' T' a lab H := by
  obtain ⟨i, t, c, o, p, X, m, e, e', y, z⟩ := h; exact ⟨i, t, c, o, p, X, s m, e, e', y.mono l x, l z⟩
theorem Known.mono (h : Known G K T σ) (b : Clean K'.book) (s : K.signed ⊆ K'.signed) (l : K.log ⊆ K'.log) (x : Common.Ext T T')
    (e : ∀ y, T'.at y = T.at y) : Known G K' T' σ := by
  obtain ⟨-, Λ, t, n⟩ := h
  exact ⟨b, Λ, ⟨by simpa only [e] using t.sum, by simpa only [e] using t.owner⟩, fun a lab H y => (n a lab H y).mono s l x⟩
variable (G) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key) (t : Tok ρ W) (c : Batch ρ) (o : Content ρ)
  (old : Signs ρ W)
def Inside (n : ℕ) : Cond ρ W := fun K T σ => K.signed = (i, t, c, o) :: old ∧ Known G K T σ ∧
  (∀ a j, (σ a j).isSome → Who K.signed j a.1) ∧ ∀ m : Fin ρ.K, n ≤ m → (σ (o.ct, m) i).isSome → Who old i o.ct
variable {G i t c o old}
theorem Inside.calm {n} {p : LK ρ W α} (h : Calm p) (x : Inside G i t c o old n K T σ) :
    ∀ r ∈ (run (p K) T).support, Inside G i t c o old n r.1.2 r.2 σ := fun r hr =>
  have l := leaves_of_path (h.later K) r hr
  ⟨l.1.trans x.1, x.2.1.mono (l.4 x.2.1.1) (l.1 ▸ fun _ y => y) l.2 (grows _ _ r hr) (at_keeps (h.calls K) r hr), l.1 ▸ x.2.2.1,
    x.2.2.2⟩
theorem look_mem {μ : Masking ρ W} {x : Pt ρ W} (m : marked x) (h : ¬ K.book.written x) :
    ∀ r ∈ (run (look (masked μ) x K) T).support, (Low.s x, mark x r.1.1) ∈ r.1.2.log := fun r hr =>
  ((leaves_of_path (Lv.look x K) r hr).2 m).resolve_left h
theorem path_value {p : L ρ W α} {v : Table ρ W → β} {f : α → β} (h : ∀ g, ∃ a, fixed g p = .pure a ∧ f a = v g) :
    ∀ r ∈ (run p T).support, ∀ g, Agrees r.2 g → f r.1 = v g := fun r hr g a => by
  obtain ⟨x, e, q⟩ := h g
  rw [mem_one e (fixed_path hr a), q]
theorem fit {p X lab} {m : Fin ρ.K} {Λ} (x : Inside G i t c o old m K T σ) (y : Picked G K T c o p X)
    (z : (Low.s (.mask X m), lab) ∈ K.log) (d : ¬ Doomed G K T) (n : ∀ a lab H, Λ a = some (lab, H) → Named G K T a lab H) :
    Fit σ Λ i (o.ct, m) lab (t.S.1 \ W.C) := by
  simp only [Doomed, not_forall, not_not] at d
  obtain ⟨s, T', l, e, hG, I, A⟩ := d
  obtain ⟨g, hg⟩ := exists_agrees (Low.law true) T'
  have I := I.2 A g hg
  have U := I.und hG
  have sg : s.kept.signed = (i, t, c, o) :: old := l.1.trans x.1
  have me : (i, t, c, o) ∈ s.kept.signed := sg ▸ List.mem_cons_self
  have op := U.opened _ _ _ (U.signed _ _ _ _ me).1
  have tr {z u u'} (h : (z, u) ∈ K.log) (h' : (z, u') ∈ K.log) : u = u' := I.value hG (l.2 h) (l.2 h')
  refine ⟨by_contra fun h => ?_, mem_sdiff.2 ⟨op.2.1, (U.made _ _ _ op.1).2.1⟩, fun a H h => ?_, fun l' H h => ?_⟩
  · obtain ⟨t', c', o', w, e'⟩ := x.2.2.2 m le_rfl (Option.isSome_iff_ne_none.2 h)
    have w' : (i, t', c', o') ∈ s.kept.signed := sg ▸ List.mem_cons_of_mem _ w
    obtain ⟨rfl, -⟩ := I.once hG w' me ((I.content hG w' me).1.1 e').1
    have := U.signedOnce
    rw [sg, List.map_cons, List.nodup_cons] at this
    exact this.1 (List.mem_map.2 ⟨_, w, rfl⟩)
  · obtain ⟨_, _, c', _, p', X', -, e₁, -, y', z'⟩ := n a lab H h
    have := A.1 _ (l.2 z') _ (l.2 z) rfl
    simp only [Low.s.injEq, Stamped.Point.mask.injEq] at this
    obtain ⟨rfl, e₂⟩ := this
    have := A.1 _ (l.2 y'.1) _ (l.2 y.1) rfl
    simp only [Low.s.injEq, Stamped.Point.challenges.injEq] at this
    exact Prod.ext (e₁.symm.trans this.1) e₂
  · obtain ⟨_, t', c', o', p', X', w, e₁, rfl, y', z'⟩ := n _ l' H h
    have w := l.1 ▸ w
    obtain ⟨eD, eμ⟩ := (I.content hG w me).1.1 e₁
    obtain ⟨eS, es, -⟩ := I.stamp hG w me eD
    obtain rfl : p' = p := by
      rw [y'.2 g (e.agrees hg), y.2 g (e.agrees hg)]; unfold digitsB offsetsB; rw [eD, eμ, es]
    obtain rfl : X' = X := tr (by simpa only [show o'.ct = o.ct from e₁] using y'.1) y.1
    exact ⟨tr z' z, by rw [eS]⟩
theorem judge_mask (p X lab v) (m : Fin ρ.K) : Judge G
    (fun K T σ => (Inside G i t c o old m K T σ ∧ Picked G K T c o p X) ∧ (Low.s (.mask X m), lab) ∈ K.log)
    (inner i t.S (o.ct, m) lab v) (summed i t.S (o.ct, m) lab v)
    fun _ K T σ => Inside G i t c o old (m + 1) K T σ ∧ Picked G K T c o p X := by
  refine .alive (reads_inner ..) fun K T σ F F' ⟨⟨⟨x, y⟩, z⟩, d⟩ _ l => ?_
  obtain ⟨cl, Λ, tie, n⟩ := x.2.1
  have me : (i, t, c, o) ∈ K.signed := x.1 ▸ List.mem_cons_self
  refine mask_le v K tie (fit x y z d n) fun u T' e tie' => l _ _ _ _ ⟨⟨x.1, ⟨cl, _, tie', fun a l' H h => ?_⟩, fun a j h => ?_,
    fun m' lt h => x.2.2.2 m' (by omega) ?_⟩, y.mono (fun _ h => h) e⟩
  · by_cases ea : a = (o.ct, m)
    · subst ea; rw [update_self] at h; cases h
      exact ⟨i, t, c, o, p, X, me, rfl, rfl, y.mono (fun _ h => h) e, z⟩
    · rw [update_of_ne ea] at h; exact (n a l' H h).mono (fun _ h => h) (fun _ h => h) e
  · by_cases ea : a = (o.ct, m)
    · subst ea; rw [update_self] at h
      by_cases ej : j = i
      · exact ⟨t, c, o, ej ▸ me, rfl⟩
      · rw [update_of_ne ej] at h; exact x.2.2.1 _ j h
    · rw [update_of_ne ea] at h; exact x.2.2.1 a j h
  · rwa [update_of_ne fun e => by have := congrArg (·.2.val) e; dsimp only at this; omega] at h
theorem judge_shares (d p X u) : Judge G (fun K T σ => Inside G i t c o old 0 K T σ ∧ Picked G K T c o p X)
    (shares i E k inner t o.ct d p X u) (shares i E k summed t o.ct d p X u)
    fun _ K T σ => Inside G i t c o old ρ.K K T σ ∧ Picked G K T c o p X := by
  refine .each (b := ρ.n) (fun n K T σ => Inside G i t c o old n K T σ ∧ Picked G K T c o p X) (fun j => ?_) fun j => ?_
  · cases p j with
    | none => exact .pure _ _
    | some x => rw [Option.elim_some]; exact reads_share i E k reads_inner t o.ct X (u j) j (d j) x.c
  have skip : Judge G (fun K T σ => Inside G i t c o old j K T σ ∧ Picked G K T c o p X) (pure (none : Option (Vec 7 Fq))) (pure none)
      fun _ K T σ => Inside G i t c o old (j + 1) K T σ ∧ Picked G K T c o p X :=
    .pure _ fun K T σ x => ⟨⟨x.1.1, x.1.2.1, x.1.2.2.1, fun m h => x.1.2.2.2 m (by omega)⟩, x.2⟩
  cases p j with
  | none => exact skip
  | some x =>
    rw [Option.elim_some, Option.elim_some]
    refine .ite ?_ skip
    refine .bind (b := ρ.n + 0) (p := look (masked inner) _) (p' := look (masked inner) _) (.calm (.look _) fun K T σ y r hr => ?_)
      (fun lab => (judge_mask p X lab _ j).bind (b := 0) (f := fun z => pure (some z)) (f' := fun z => pure (some z))
        (fun _ => .pure _ fun _ _ _ y => y) fun _ => .pure _ _) fun _ => (reads_inner i t.S (o.ct, j) _ _).map _
    exact ⟨⟨y.1.calm (.look _) r hr, y.2.mono (leaves_of_path ((Calm.look _).later K) r hr).2 (grows _ _ r hr)⟩,
      look_mem (x := .mask X j) rfl (fun q => nomatch y.1.2.1.1 _ q) r hr⟩
theorem Judge.learn {p : LK ρ W α} (h : Calm p) {A : Table ρ W → Prop} {A' : α → Table ρ W → Prop}
    (l : ∀ K T, ∀ r ∈ (run (p K) T).support, ∀ g, Agrees r.2 g → A g → A' r.1.1 g) :
    Judge G (fun K T σ => Inside G i t c o old 0 K T σ ∧ ∀ g, Agrees T g → A g) p p
      fun a K T σ => Inside G i t c o old 0 K T σ ∧ ∀ g, Agrees T g → A' a g :=
  .calm h fun K T _ x r hr => ⟨x.1.calm h r hr, fun g a => l K T r hr g a (x.2 g ((grows _ _ r hr).agrees a))⟩
theorem judge_answers (d) : Judge G (fun K T σ => Inside G i t c o old 0 K T σ ∧ ∀ g, Agrees T g → d = digitsB g o)
    (answers (masked inner) G i E k t c.total o.D o.mu o.ct d) (answers (masked summed) G i E k t c.total o.D o.mu o.ct d)
    fun _ K T σ => Known G K T σ ∧ ∀ a j, (σ a j).isSome → Who K.signed j a.1 := by
  have R (p X u) : Reads (ρ.K * ρ.n) (shares i E k inner t o.ct d p X u >>= fun z => pure (p, z)) :=
    (reads_shares i E k reads_inner t o.ct d p X u).bind (b' := 0) fun _ => .pure _ _
  have R₂ (p X) := ((Calm.up (calls_sample (unif (Fin ρ.K → Fin 64 → B 8)))).toReads.bind (R p X)).mono (Nat.zero_add _).le
  have R₃ (p) := ((Calm.look (μ := inner) (.challenges o.ct (cts p))).toReads.bind (R₂ p)).mono (Nat.zero_add _).le
  refine .bind (b := ρ.K * ρ.n) (.learn (A' := fun y g => d = digitsB g o ∧ y = offsetsB g o)
    (.each fun j => .look (μ := inner) (.offset o.D o.mu j)) fun K T r hr g a q => ⟨q, path_value (f := Prod.fst)
      (fun g => ⟨_, fixed_offsets g false false inner .., rfl⟩) r hr g a⟩) (fun y => ?_)
    fun y => ((Calm.onF _).toReads.bind R₃).mono (Nat.zero_add _).le
  refine .bind (b := ρ.K * ρ.n) (.learn (A' := fun p g => p = picksAt g.f G.A c.total o.mu (digitsB g o) (offsetsB g o))
    (.onF (μ := inner) _) fun K T r hr g a q => (path_value (f := Prod.fst) (v := fun g => picksAt g.f G.A c.total o.mu d y)
      (fun g => ⟨_, fixed_onF g false false inner (noDraw_picks noDraw_call _ _ _ _ _) K, eval_picks ..⟩) r hr g a).trans
      (by rw [q.1, q.2])) (fun p => ?_) R₃
  refine .bind (b := ρ.K * ρ.n) (Q := fun X K T σ => Inside G i t c o old 0 K T σ ∧ Picked G K T c o p X)
    (.calm (.look (μ := inner) (.challenges o.ct (cts p))) fun K T σ x r hr => ⟨x.1.calm (.look (μ := inner) (.challenges o.ct (cts p))) r hr,
      look_mem (x := .challenges o.ct (cts p)) rfl (fun q => nomatch x.1.2.1.1 _ q) r hr, fun g a => x.2 g ((grows _ _ r hr).agrees a)⟩)
    (fun X => ?_) (R₂ p)
  exact .bind (b := ρ.K * ρ.n) (Q := fun _ K T σ => Inside G i t c o old 0 K T σ ∧ Picked G K T c o p X)
    (.calm (.up (calls_sample _)) fun K T σ x r hr => ⟨x.1.calm (.up (calls_sample _)) r hr,
      x.2.mono (leaves_of_path ((Calm.up (calls_sample _)).later K) r hr).2 (grows _ _ r hr)⟩)
    (fun u => (judge_shares E k d p X u).bind (b := 0) (fun _ => .pure _ fun _ _ _ y => ⟨y.1.2.1, y.1.2.2.1⟩) fun _ => .pure _ _)
    (R p X)
theorem judge_rest (room : Room) (s : Link ρ W) : Judge G (fun K T σ => Inside G i t c o old 0 K T σ ∧ ∀ g, Agrees T g → True)
    (rest G i E k room inner s t c o) (rest G i E k room summed s t c o)
    fun _ K T σ => Known G K T σ ∧ ∀ a j, (σ a j).isSome → Who K.signed j a.1 := by
  have done {A : Tb ρ W → Prop} (r : Signed ρ W) : Judge G (fun K T σ => Inside G i t c o old 0 K T σ ∧ A T) (pure r) (pure r)
    fun _ K T σ => Known G K T σ ∧ ∀ a j, (σ a j).isSome → Who K.signed j a.1 := .pure _ fun _ _ _ y => ⟨y.1.2.1, y.1.2.2.1⟩
  have R (d) (f : _ → Signed ρ W) : Reads (ρ.K * ρ.n) (answers (masked inner) G i E k t c.total o.D o.mu o.ct d >>= fun r => pure (f r)) :=
    (reads_answers G i E k reads_inner ..).bind (b' := 0) fun _ => .pure _ _
  refine .ite (.bind (b := 0 + ρ.K * ρ.n) (.learn (A' := fun d g => d = digitsB g o)
    (.each fun j => .look (μ := inner) (.digits o.D o.mu j)) fun K T r hr g a _ => path_value (f := Prod.fst)
      (fun g => ⟨_, fixed_digits g false false inner .., rfl⟩) r hr g a) (fun d => .ite ?_ (done _)) fun d =>
    .ite ((Calm.up (calls_sample _)).toReads.bind fun _ => .ite (.pure _ _) (R d _)) (.pure _ _)) (done _)
  exact .bind (b := ρ.K * ρ.n) (.learn (A' := fun _ g => d = digitsB g o) (.up (calls_sample _)) fun _ _ _ _ _ _ q => q)
    (fun _ => .ite (done _) ((judge_answers E k d).bind (b := 0) (fun _ => .pure _ fun _ _ _ y => y) fun _ => .pure _ _))
    fun _ => .ite (.pure _ _) (R d _)
end Rime.Mldsa87.Share.Mk
