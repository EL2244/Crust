import Model.TR.SlD
set_option linter.unusedSimpArgs false
namespace E2E.TR.Se
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist E2E.TR
variable {K : Kem1} [Tb K] {s b d : ISt K} {α β : Type} {R : α → β → Prop}
attribute [local irreducible] unifT ISt.expose

def PosOk (s : ISt K) : Prop := ∀ e ∈ s.link, seedPos e.1 = seedPos e.2.1
theorem PosOk.root (h : PosOk s) (n : KN K) : seedPos (s.root n).1 = seedPos n := by
  rcases root_cases s n with ⟨_, e⟩ | ⟨e, he, a, q⟩
  · rw [e]
  · rw [q, ← a, h e he]
theorem PosOk.cls (h : PosOk s) {a u : KN K} (q : Cls s a u) : seedPos u = seedPos a := by rw [← h.root u, ← h.root a, q]
theorem seed_opens {a : KN K} (h : seedPos a ≠ none) : a.opens = some .seed ∧ isVal a = false := by
  cases a with
  | der k c => cases c <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl h
  | _ => exact absurd rfl h
def Held (s : ISt K) (a b : KN K) : Prop :=
  (look s.opened a).isSome ∨ (look s.opened b).isSome ∨ (look s.link b).isSome ∨ ∃ e ∈ s.link, e.2.1 = b
structure Tl (s b : ISt K) (L : List (KN K × KN K)) : Prop where
  fr : Fr s b
  eq : b = { s with opened := b.opened, link := b.link }
  wk : Wk b
  pos : PosOk b
  link : ∀ e ∈ b.link, e ∈ s.link ∨ ∃ p ∈ L, p.1 ≠ p.2 ∧ e.1 = p.2 ∧ e.2.1 = (s.root p.1).1
  keep : ∀ e ∈ s.link, e ∈ b.link
  opened : ∀ u, (look b.opened u).isSome → (look s.opened u).isSome ∨
    (u.opens ≠ none ∧ ∃ p ∈ L, p.1 ≠ p.2 ∧ (Cls s p.1 u ∨ Cls s p.2 u) ∧ Held s p.1 p.2)
theorem Tl.refl (W : Wk s) (P : PosOk s) (L) : Tl s s L := ⟨.refl s, rfl, W, P, fun _ h => .inl h, fun _ h => h, fun _ h => .inl h⟩
def Pair (p : KN K × KN K) : Prop := p.1 = p.2 ∨ (seedPos p.1 = seedPos p.2 ∧ seedPos p.1 ≠ none)
theorem Tl.far {p} (T : Tl s b [p]) (P : PosOk s) (hp : Pair p) {u : KN K} (hu : p.1 ≠ p.2 → seedPos u ≠ seedPos p.1) :
    look b.link u = look s.link u ∧ ((look b.opened u).isSome → (look s.opened u).isSome) ∧ ∀ e ∈ b.link, e.2.1 = u → e ∈ s.link := by
  refine ⟨?_, fun q => (T.opened u q).resolve_right fun ⟨_, p', m, ne, c, _⟩ => ?_, fun e he q => (T.link e he).resolve_right fun ⟨p', m, ne, _, r⟩ => ?_⟩
  · cases e : look s.link u with
    | some v => exact look_of_mem T.wk.cls.1 (T.keep _ (bx_mem e))
    | none =>
      cases e' : look b.link u with
      | none => rfl
      | some v =>
        rcases T.link _ (bx_mem e') with q | ⟨p', m, ne, q, _⟩
        · exact absurd (List.mem_map_of_mem (f := (·.1)) q) (look_none.1 e)
        · cases List.mem_singleton.1 m
          exact absurd ((congrArg seedPos q).trans (hp.resolve_left ne).1.symm) (hu ne)
  · cases List.mem_singleton.1 m
    exact hu ne (c.elim P.cls fun c => (P.cls c).trans (hp.resolve_left ne).1.symm)
  · cases List.mem_singleton.1 m
    exact hu ne (by rw [← q, r, P.root])
theorem pc_tie (t pd) (W : Wk s) (P : PosOk s) {p : KN K × KN K} (hp : Pair p) {f : ISt K → Bytes → KP K α} {f' : ISt K → Bytes → KP K β}
    (h : ∀ b v, Tl s b [p] → PC R (f b v) (f' (re b t pd) v)) : PC R (s.tie p.1 p.2 f) ((re s t pd).tie p.1 p.2 f') := by
  obtain ⟨a, u⟩ := p
  unfold ISt.tie
  simp only [re_bytes, show (re s t pd).link = s.link from rfl, show (re s t pd).root = s.root from rfl]
  split
  · exact h s _ (.refl W P _)
  rename_i ne
  obtain ⟨p1, p2⟩ := hp.resolve_left ne
  obtain ⟨sa, va⟩ := seed_opens p2
  obtain ⟨su, vu⟩ := seed_opens (p1 ▸ p2)
  dsimp only at *
  split
  · rename_i c
    obtain ⟨c1, c2, c3, c4⟩ := c
    rw [bytes_sec va] at c1; rw [bytes_sec vu] at c2
    have r0 : (s.root a).1 ≠ u ∧ look s.opened (s.root a).1 = none ∧ (s.root a).1.opens = some .seed := by
      rcases root_cases s a with ⟨_, e⟩ | ⟨e, he, q1, q⟩
      · rw [e]; exact ⟨ne, c1, sa⟩
      · obtain ⟨_, d2, _, d4⟩ := W.cls.2 e he
        rw [q]; rw [q1, c1] at d4; exact ⟨c4 e he, by simpa using d4, d2⟩
    refine .same fun y => h { s with link := (u, (s.root a).1, xorB (s.root a).2 (bytesOf y)) :: s.link } _
      ⟨Fr.pl s (fun _ q => q) _, rfl, ⟨W.opened, W.own, ⟨List.nodup_cons.2 ⟨look_none.1 c3, W.cls.1⟩, fun e he => ?_⟩, W.tagop, W.hsec, W.sent⟩,
        fun e he => ?_, fun e he => ?_, fun _ q => List.mem_cons_of_mem _ q, fun _ q => .inl q⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨su, r0.2.2, (bx_ne r0.1.symm).trans (root_free W a), by dsimp only; rw [c2, r0.2.1]⟩
      · obtain ⟨d1, d2, d3, d4⟩ := W.cls.2 e he
        exact ⟨d1, d2, (bx_ne (c4 e he).symm).trans d3, d4⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact p1.symm.trans (P.root a).symm
      · exact P e he
    · exact (List.mem_cons.1 he).elim (fun q => .inr ⟨_, List.mem_singleton.2 rfl, ne, by rw [q], by rw [q]⟩) .inl
  · rename_i c
    have held : Held s a u := byContradiction fun q => c ⟨
      (bytes_sec va).trans (Option.not_isSome_iff_eq_none.1 fun z => q (.inl z)),
      (bytes_sec vu).trans (Option.not_isSome_iff_eq_none.1 fun z => q (.inr (.inl z))),
      Option.not_isSome_iff_eq_none.1 fun z => q (.inr (.inr (.inl z))), fun e he z => q (.inr (.inr (.inr ⟨e, he, z⟩)))⟩
    refine pc_expose t pd W (.inr (.inl sa)) fun b E => pc_expose t pd E.wk (.inr (.inl su)) fun d E' => ?_
    rw [re_bytes, re_bytes]
    have X := E.trans E' (C := fun v => Cls s a v ∨ Cls s u v) (fun _ q => .inl q) fun _ q => .inr (E.cls ▸ q)
    exact h d _ ⟨X.fr, by rw [X.eq], X.wk, by unfold PosOk; rw [X.link]; exact P, fun _ q => .inl (X.link ▸ q), fun _ q => X.link ▸ q,
      fun v q => (X.new v q).imp_right fun ⟨z, k⟩ => ⟨by rcases k with k | k <;> simp [k], _, List.mem_singleton.2 rfl, ne, z, held⟩⟩
theorem pc_tieAll (t pd) : ∀ (L : List (KN K × KN K)) (s : ISt K), Wk s → PosOk s → (∀ p ∈ L, Pair p) →
    L.Pairwise (fun p q => p.1 ≠ p.2 → q.1 ≠ q.2 → seedPos q.1 ≠ seedPos p.1) →
    ∀ {f : ISt K → List Bytes → KP K α} {f' : ISt K → List Bytes → KP K β},
    (∀ b v, Tl s b L → PC R (f b v) (f' (re b t pd) v)) → PC R (ISt.tieAll L s f) (ISt.tieAll L (re s t pd) f')
  | [], s, W, P, _, _, _, _, h => h s [] (.refl W P _)
  | p :: L, s, W, P, hp, pw, _, _, h => by
    rw [List.pairwise_cons] at pw
    have h0 := hp p List.mem_cons_self
    refine pc_tie t pd W P h0 fun b v T => pc_tieAll t pd L b T.wk T.pos (fun q hq => hp q (List.mem_cons_of_mem _ hq)) pw.2 fun d vs T' => ?_
    have far : ∀ q ∈ L, q.1 ≠ q.2 → ∀ u, seedPos u = seedPos q.1 → look b.link u = look s.link u ∧
        ((look b.opened u).isSome → (look s.opened u).isSome) ∧ ∀ e ∈ b.link, e.2.1 = u → e ∈ s.link := fun q hq ne u e =>
      T.far P h0 fun z => e ▸ pw.1 q hq z ne
    have rt : ∀ q ∈ L, q.1 ≠ q.2 → ∀ u, seedPos u = seedPos q.1 → b.root u = s.root u := fun q hq ne u e => by
      unfold ISt.root; rw [(far q hq ne u e).1]
    refine h d _ ⟨T.fr.trans T'.fr, by rw [T'.eq, T.eq], T'.wk, T'.pos, fun e he => ?_, fun e he => T'.keep e (T.keep e he), fun u q => ?_⟩
    · rcases T'.link e he with q | ⟨q, hq, ne, a1, a2⟩
      · exact (T.link e q).imp_right fun ⟨p', m, r⟩ => ⟨p', List.mem_singleton.1 m ▸ List.mem_cons_self, r⟩
      · exact .inr ⟨q, List.mem_cons_of_mem _ hq, ne, a1, by rw [a2, rt q hq ne _ rfl]⟩
    · rcases T'.opened u q with q | ⟨k, q, hq, ne, c, hd⟩
      · exact (T.opened u q).imp_right fun ⟨k, p', m, r⟩ => ⟨k, p', List.mem_singleton.1 m ▸ List.mem_cons_self, r⟩
      · have e2 : seedPos q.2 = seedPos q.1 := ((hp q (List.mem_cons_of_mem _ hq)).resolve_left ne).1.symm
        refine .inr ⟨k, q, List.mem_cons_of_mem _ hq, ne, c.imp (fun c => ?_) fun c => ?_, ?_⟩
        · have := T.pos.cls c; unfold Cls at c ⊢; rwa [rt q hq ne u this, rt q hq ne _ rfl] at c
        · have := (T.pos.cls c).trans e2; unfold Cls at c ⊢; rwa [rt q hq ne u this, rt q hq ne _ e2] at c
        · rcases hd with z | z | z | ⟨e, he, z⟩
          · exact .inl ((far q hq ne _ rfl).2.1 z)
          · exact .inr (.inl ((far q hq ne _ e2).2.1 z))
          · exact .inr (.inr (.inl ((far q hq ne _ e2).1 ▸ z)))
          · exact .inr (.inr (.inr ⟨e, (far q hq ne _ e2).2.2 e he z, z⟩))
theorem Tl.vk {L} (h : Tl s b L) (th i w ids u) : look b.opened (.vk th i w ids u) = look s.opened (.vk th i w ids u) := by
  cases e : look s.opened (.vk th i w ids u) with
  | some v => exact h.fr.opened _ _ e
  | none => exact Option.not_isSome_iff_eq_none.1 fun q => (h.opened _ q).elim (by simp [e]) fun q => q.1 rfl

end E2E.TR.Se
