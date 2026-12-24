import Moulin.Proof.Majority.End.Stay
import Moulin.Proof.Majority.Link.FullHost
noncomputable section
namespace Moulin.Engine.Maj.Full
open Classical Finset
variable {G : Setup} {F : Face G} {ρ : Rules G} {w w' : World G} {c : ℕ} {a b : Run G} {d : Digest G} {i j : Party G}

structure Footed (ρ : Rules G) (w : World G) (c : ℕ) (a : Run G) : Prop where
  seat : a.seat ∈ a.dg.t.old ∪ a.dg.t.new
  nonce : End.Nonced c a
  table : ∀ R ∈ a.dg.rid, (w.tables.lookup R).isSome
  wait : ∀ y ∈ a.wait, ∃ l s, l.length = a.dg.past.length ∧ (ρ.steps a.dg.t a.seat).after l = .fly s y.2 ∧ y.1 = s.echo
def Firm (ρ : Rules G) (w : World G) : Prop := ∀ c a, w.runs[c]? = some a → Footed ρ w c a
def Has (w : World G) (i : Party G) (d : Digest G) : Prop := ∃ a, w.mate d i = some a ∧ 2 ≤ a.dg.past.length
def Holds (ρ : Rules G) (w w' : World G) : Prop := ∀ i d, Has w i d → Has w' i d ∧ w'.seals ρ d i = w.seals ρ d i
theorem Holds.refl : Holds ρ w w := fun _ _ h => ⟨h, rfl⟩
theorem Holds.trans {w'' : World G} (h : Holds ρ w w') (h' : Holds ρ w' w'') : Holds ρ w w'' := fun i d a =>
  ⟨(h' i d (h i d a).1).1, (h' i d (h i d a).1).2.trans (h i d a).2⟩
theorem firm_empty : Firm ρ .empty := fun _ _ h => nomatch h
theorem of_mate (h : w.mate d i = some a) : (∃ c : ℕ, w.runs[c]? = some a) ∧ a.seat = i ∧ a.dg.past ≠ [] ∧ a.dg.rid = d.rid := by
  obtain ⟨e1, e2, e3⟩ : a.seat = i ∧ a.dg.rid.isSome ∧ a.dg.rid = d.rid := by simpa using List.find?_some h
  exact ⟨List.getElem?_of_mem (List.mem_of_find?_eq_some h), e1, fun e => by simp [Digest.rid, e] at e2, e3⟩
theorem Firm.once (h : Firm ρ w) {c' : ℕ} (ha : w.runs[c]? = some a) (hb : w.runs[c']? = some b) (hp : a.dg.past ≠ [])
    (hs : b.seat = a.seat) (hr : b.dg.rid = a.dg.rid) : c' = c := by
  have ht := End.task_of_rid hr (hr ▸ End.rid_isSome hp)
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 hp)
  obtain ⟨r', e'⟩ : ∃ r', b.dg.past.getLast? = some r' :=
    Option.isSome_iff_exists.1 (by simpa [Digest.rid] using show b.dg.rid.isSome from hr ▸ End.rid_isSome hp)
  have n1 := (h c a ha).nonce r e
  have n2 := (h c' b hb).nonce r' e'
  have : r'.nonces a.seat = r.nonces a.seat := by
    simp only [Digest.rid, e, e', ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    simpa only [if_pos (h c a ha).seat, Option.some.injEq] using congrFun hr.2.1 a.seat
  rw [hs, this, n1] at n2
  exact (Sum.inl.inj n2).symm
theorem Firm.mate (h : Firm ρ w) (ha : w.runs[c]? = some a) (hp : a.dg.past ≠ []) : w.mate a.dg a.seat = some a := by
  have hm : (w.mate a.dg a.seat).isSome := by
    simp only [World.mate, List.find?_isSome, decide_eq_true_eq]
    exact ⟨a, List.mem_of_getElem? ha, rfl, End.rid_isSome hp, rfl⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨⟨c', hc⟩, e1, -, e3⟩ := of_mate hb
  obtain rfl := h.once ha hc hp e1 e3
  rw [hb, ← hc, ha]
theorem holds_later (h : Firm ρ w) (h' : Firm ρ w') (l : End.Later w w') : Holds ρ w w' := by
  rintro i d ⟨a, ha, h2⟩
  obtain ⟨⟨c, hc⟩, rfl, hp, hr⟩ := of_mate ha
  obtain ⟨b, hb, g⟩ := l.runs c a hc
  have hb' : w'.mate d a.seat = some b := by
    rw [← End.mate_congr w' ((g.rid hp).trans hr), ← g.seat]
    exact h'.mate hb (List.ne_nil_of_length_pos (by have := g.past.length_le; omega))
  refine ⟨⟨b, hb', h2.trans g.past.length_le⟩, ?_⟩
  have hT : w'.table b.dg = w.table a.dg := by
    unfold World.table
    rw [g.rid hp]
    cases hR : a.dg.rid with
    | none => rfl
    | some R => rw [Option.bind_some, Option.bind_some, l.tables R ((h c a hc).table R hR)]
  obtain ⟨e1, e2, e3⟩ := g.two h2
  simp only [World.seals, ha, hb', Option.elim_some, World.before, hT, e1, e2, e3, g.seat]

theorem after_snoc {β : Type} {p : Flow G β} {l s k} (h : p.after l = .fly s k) (r : Got G) : p.after (l ++ [r]) = k r := by
  induction l generalizing p with
  | nil => cases p <;> cases h; cases e : k r <;> simp only [List.nil_append, Flow.after, e]
  | cons x l ih => cases p with
    | fly s' k' => exact ih h
    | done => cases h
    | fail => cases h
theorem Firm.set (h : Firm ρ w) (hr : w'.runs = w.runs.set c b) (ht : ∀ R, (w.tables.lookup R).isSome → (w'.tables.lookup R).isSome)
    (hb : Footed ρ w' c b) : Firm ρ w' := fun n x hx => by
  rw [hr] at hx
  by_cases e : c = n
  · subst e
    obtain rfl : b = x := by
      have := (List.getElem?_eq_some_iff.1 hx).1
      rw [List.length_set] at this
      exact Option.some.inj ((List.getElem?_set_self this).symm.trans hx)
    exact hb
  · have f := h n x ((List.getElem?_set_ne e).symm.trans hx)
    exact ⟨f.seat, f.nonce, fun R hR => ht R (f.table R hR), f.wait⟩
theorem Firm.same (h : Firm ρ w) (hr : w'.runs = w.runs) (ht : ∀ R, (w.tables.lookup R).isSome → (w'.tables.lookup R).isSome) :
    Firm ρ w' := fun n x hx => let f := h n x (hr ▸ hx); ⟨f.seat, f.nonce, fun R hR => ht R (f.table R hR), f.wait⟩
theorem Firm.drop (h : Firm ρ w) (ha : w.runs[c]? = some a) : Firm ρ (w.drop c a) :=
  h.set rfl (fun _ => id) ⟨(h c a ha).seat, (h c a ha).nonce, (h c a ha).table, nofun⟩
theorem Firm.settle (h : Firm ρ w) (h1 : b.seat ∈ b.dg.t.old ∪ b.dg.t.new) (h2 : End.Nonced c b)
    (h3 : ∀ R ∈ b.dg.rid, (w.tables.lookup R).isSome) {l : List (Got G)} (hl : l.length = b.dg.past.length) :
    Firm ρ (w.settle ρ c b ((ρ.steps b.dg.t b.seat).after l)).2 := by
  cases e : (ρ.steps b.dg.t b.seat).after l with
  | fly s k => exact h.set rfl (fun _ => id) ⟨h1, h2, h3, fun y hy => by cases hy; exact ⟨l, s, hl, e, rfl⟩⟩
  | done κ => exact h.set rfl (fun _ => id) ⟨h1, h2, h3, nofun⟩
  | fail => exact h.set rfl (fun _ => id) ⟨h1, h2, h3, nofun⟩
theorem coinFor_keeps (e g) : (w.coinFor a e g).2.runs = w.runs ∧ (w.coinFor a e g).2.tables = w.tables := by
  unfold World.coinFor World.noteFour
  split
  · split
    · exact ⟨rfl, rfl⟩
    · cases g <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem noteTable_keeps (T) : (w.noteTable d T).runs = w.runs ∧ End.Later w (w.noteTable d T) ∧
    ∀ R ∈ d.rid, ((w.noteTable d T).tables.lookup R).isSome := by
  unfold World.noteTable
  rcases hR : d.rid with _ | R
  · exact ⟨rfl, .refl w, nofun⟩
  dsimp only
  split
  · exact ⟨rfl, .refl w, fun _ e => by cases e; assumption⟩
  · rename_i h
    refine ⟨rfl, ⟨fun _ a h => ⟨a, h, .refl a⟩, fun h => h, fun R' hQ => ?_⟩, fun _ e => by cases e; simp⟩
    show List.lookup R' ((R, _) :: w.tables) = _
    have : (R' == R) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      exact h hQ
    rw [List.lookup_cons, this]
theorem post_firm (h : Firm ρ w) (x : Move F) (z) : Firm ρ (Maj.post ρ x w z).2 ∧ End.Later w (Maj.post ρ x w z).2 := by
  have same : Firm ρ w ∧ End.Later w w := ⟨h, .refl w⟩
  have drop {c a} (ha : w.runs[c]? = some a) : Firm ρ (w.drop c a) ∧ End.Later w (w.drop c a) :=
    ⟨h.drop ha, .set ha (b := { a with wait := none }) ⟨rfl, rfl, List.suffix_rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩ id rfl rfl⟩
  cases x with
  | base | look => exact same
  | start j t =>
    simp only [Maj.post]
    split
    · rename_i k
      have f : Firm ρ { w with runs := w.runs ++ [newRun j t] } := fun n x hx => by
        by_cases hc : n < w.runs.length
        · have f := h n x ((List.getElem?_append_left hc).symm.trans hx); exact ⟨f.seat, f.nonce, f.table, f.wait⟩
        · obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? ((List.getElem?_append_right (by omega)).symm.trans hx))
          exact ⟨(mem_sdiff.1 k.2.1).1, fun _ h => (by cases h), fun _ h => (by cases h), nofun⟩
      have e : ρ.steps t j = (ρ.steps (newRun j t).dg.t (newRun j t).seat).after [] := by
        show _ = (ρ.steps t j).after []; cases ρ.steps t j <;> rfl
      refine ⟨e ▸ f.settle (mem_sdiff.1 k.2.1).1 (fun _ h => by cases h) (fun _ h => by cases h) rfl, End.Later.trans ?_ (End.later_settle (by simp) (.refl _) id _)⟩
      refine ⟨fun c a ha => ⟨a, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1).trans ha, .refl a⟩,
        fun _ c b hb => (f c b hb).nonce, fun _ _ => rfl⟩
    · exact same
  | audit c =>
    simp only [Maj.post]
    rcases ha : w.runs[c]? with _ | a
    · exact same
    · rw [Option.filter_some]; split; exacts [drop ha, same]
  | coin d =>
    simp only [Maj.post]
    split
    · unfold World.noteFour
      split
      · exact same
      · cases z; exacts [same, ⟨h.same rfl fun _ => id, .of_eq rfl rfl⟩]
    · exact same
  | gate c l v =>
    simp only [Maj.post]
    split
    · exact same
    · split
      · dsimp only; split; exacts [⟨h.same rfl fun _ => id, .of_eq rfl rfl⟩, same]
      · exact same
  | reply c r p =>
    simp only [Maj.post]
    split
    · exact same
    · rename_i a ha
      split
      · exact same
      · rename_i e k hw
        split
        · rename_i hA
          obtain ⟨k1, k2⟩ := coinFor_keeps (w := w) (a := a) e z.1
          split
          · exact same
          · rename_i g w₁ hc
            rw [hc] at k1 k2
            obtain ⟨n1, n2, n3⟩ := noteTable_keeps (w := w₁) (d := (a.took r p).dg) z.2.1
            have f := h c a ha
            obtain ⟨l, s, hl, hs, -⟩ := f.wait _ hw
            have nn : End.Nonced c a → End.Nonced c { a.took r p with lo := if a.Draws then z.2.2 else a.lo } := fun n x hx => by
              cases e : a.dg.past with
              | nil => obtain rfl : r = x := by simpa [Run.took, e] using hx
                       exact (hA.1 e).1
              | cons y l => exact n x (by simpa [Run.took, e, List.getLast?_cons_cons] using hx)
            have f₁ : Firm ρ (w₁.noteTable (a.took r p).dg z.2.1) :=
              h.same (n1.trans k1) fun R hR => by rw [n2.tables R (k2 ▸ hR)]; exact k2 ▸ hR
            refine ⟨?_, (End.Later.of_eq k1 k2).trans (n2.trans (End.later_settle (a := a) (by rw [n1, k1]; exact ha) ?_ nn _))⟩
            · rw [← show _ = k ⟨r.body, g⟩ from after_snoc hs _]
              exact f₁.settle (b := { a.took r p with lo := if a.Draws then z.2.2 else a.lo }) f.seat (nn f.nonce) n3
                (by simp [Run.took, hl])
            · exact ⟨rfl, rfl, List.suffix_cons _ _, fun h => ⟨if_neg (by omega), if_neg (by omega),
                if_neg fun k => by have := k.1; omega⟩, fun h => if_neg (by omega)⟩
        · exact drop ha

theorem holds_of_eq (hr : w'.runs = w.runs) (ht : w'.tables = w.tables) : Holds ρ w w' := fun i d h => by
  simp only [Has, World.seals, World.mate, World.before, World.table, hr, ht] at h ⊢; exact ⟨h, trivial⟩
theorem lookup_refit (l : List (Rid G × Table G)) (R R' : Rid G) (f : Table G → Table G) :
    (l.map fun e => if e.1 = R then (R, f e.2) else e).lookup R' = (l.lookup R').map fun T => if R' = R then f T else T := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨Q, T⟩ := e
    by_cases h : Q = R <;> by_cases h' : R' = Q <;> simp_all [List.lookup_cons, beq_false_of_ne]
def redealt (ρ : Rules G) (w : World G) (c : ℕ) (a : Run G) (R : Rid G) (y : Sent G × Body G × (Party G → Engine.Dealt))
    (π : Keys.Arcs G) : Seen G × World G :=
  let w' : World G := { w with tables := w.tables.map fun e => if e.1 = R then (R, e.2.refit a.seat π) else e }
  let s := sight ρ a.dg.t a.seat y.1 (w'.own ρ a)
  (some s, { w' with runs := w.runs.set c { a with log := (y.1, s) :: a.log.tail } })
theorem redeal_cases (w : World G) (c : ℕ) : (∀ π, w.redeal ρ c π = (none, w)) ∨
    ∃ a R y, w.runs[c]? = some a ∧ a.dg.rid = some R ∧ a.log.head? = some y ∧ ∀ π, w.redeal ρ c π = redealt ρ w c a R y π := by
  unfold World.redeal
  rcases ha : w.runs[c]? with _ | a
  · exact .inl fun _ => rfl
  rcases hR : a.dg.rid with _ | R
  · exact .inl fun _ => by simp [hR]
  rcases hy : a.log.head? with _ | y
  · exact .inl fun _ => by simp [hy]
  · exact .inr ⟨a, R, y, rfl, hR, hy, fun _ => by simp [hR, hy, redealt]⟩
theorem map_set_same {β : Type} {f : Run G → β} (ha : w.runs[c]? = some a) (e : f b = f a) : (w.runs.set c b).map f = w.runs.map f := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  rw [List.map_set, e, ← List.map_set, List.set_getElem_self]
theorem redeal_view {β : Type} (f : Run G → β) (hf : ∀ a l, f { a with log := l } = f a) (π) :
    (w.redeal ρ c π).2.runs.map f = w.runs.map f := by
  rcases redeal_cases (ρ := ρ) w c with e | ⟨a, R, y, ha, -, -, e⟩ <;> rw [e]
  exact map_set_same ha (hf _ _)
theorem Firm.redeal (h : Firm ρ w) (π) : Firm ρ (w.redeal ρ c π).2 := by
  rcases redeal_cases (ρ := ρ) w c with e | ⟨a, R, y, ha, -, -, e⟩ <;> rw [e]
  · exact h
  have t (Q) (hQ : (w.tables.lookup Q).isSome) : ((redealt ρ w c a R y π).2.tables.lookup Q).isSome := by
    show (List.lookup Q (List.map _ _)).isSome
    rw [lookup_refit w.tables R Q (·.refit a.seat π), Option.isSome_map]; exact hQ
  have f := h c a ha
  exact h.set rfl t ⟨f.seat, f.nonce, fun Q hQ => t Q (f.table Q hQ), f.wait⟩
theorem holds_redeal (h : Firm ρ w) (ha : w.runs[c]? = some a) (h1 : a.dg.past.length = 1) {π : Keys.Arcs G}
    (hπ : ∀ i, π i ≠ none → w.mate a.dg i = none) : Holds ρ w (w.redeal ρ c π).2 := by
  have h' := h.redeal (c := c) π
  rcases redeal_cases (ρ := ρ) w c with e | ⟨a', R, y, ha', hR, -, e⟩ <;> rw [e] at h' ⊢
  · exact .refl
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
  rintro i d ⟨b, hb, h2⟩
  obtain ⟨⟨n, hn⟩, rfl, hp, hr⟩ := of_mate hb
  have ne : c ≠ n := by rintro rfl; cases ha.symm.trans hn; omega
  have hb' : (redealt ρ w c a R y π).2.mate d b.seat = some b := by
    rw [← End.mate_congr _ hr]; exact h'.mate ((List.getElem?_set_ne ne).trans hn) hp
  refine ⟨⟨b, hb', h2⟩, ?_⟩
  simp only [World.seals, hb, hb', Option.elim_some]
  congr 1
  simp only [World.before, World.table, redealt]
  congr 1; funext j
  rcases hQ : b.dg.rid with _ | Q
  · rfl
  simp only [Option.bind_some, lookup_refit w.tables R Q (·.refit a.seat π)]
  rcases w.tables.lookup Q with _ | T
  · rfl
  simp only [Option.map_some, Option.getD_some]
  split_ifs with hj hq
  · rfl
  · subst hq
    have hs : b.seat ≠ a.seat := fun e => ne (h.once hn ha hp e.symm (hR.trans hQ.symm))
    have hπ' : π b.seat = none := by_contra fun k => by
      have := hπ _ k
      rw [End.mate_congr w (hR.trans hQ.symm), h.mate hn hp] at this; cases this
    simp only [Table.refit, if_neg hs, hπ', Option.elim_none, ite_self]
  · rfl
theorem paired_firm (h : Firm ρ w) {x : Move F} {y} (hy : Paired ρ x w y) : Firm ρ y.2 ∧ Holds ρ w y.2 := by
  have plain (z) : Firm ρ (Maj.post ρ x w z).2 ∧ Holds ρ w (Maj.post ρ x w z).2 :=
    ⟨(post_firm h x z).1, holds_later h (post_firm h x z).1 (post_firm h x z).2⟩
  cases x with
  | reply c r p =>
    obtain ⟨z, rfl | ⟨a, ha, -, h1, T, rfl⟩⟩ := hy
    · exact plain z
    · refine ⟨(plain z).1.redeal _, (plain z).2.trans (holds_redeal (plain z).1 ha h1 fun i hi => ?_)⟩
      by_contra k
      exact hi (if_neg fun f => k (Option.isNone_iff_eq_none.1 f.2.2))
  | _ => obtain ⟨z, rfl⟩ := hy; exact plain z
end Moulin.Engine.Maj.Full
