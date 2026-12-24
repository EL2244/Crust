import Refine.Freshet.Proof.Game.Joint
import Common.Tools.Encoding
/-! # Each mark that the reduction notes is a value of the table of hashes -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal
variable [Lock] {Y : Setting}

abbrev Seen (Y : Setting) := Tab (Views.Point.Ans (St := Y.St))
/-- The second table holds all values of the first. -/
def Grown (T T' : Seen Y) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Grown.trans {T T' T'' : Seen Y} (h : Grown T T') (h' : Grown T' T'') : Grown T T'' := fun z v e => h' z v (h z v e)
theorem Grown.ro {z} {T : Seen Y} {r} (hr : r ∈ (ro Views.Point.law z T).support) : Grown T r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨e, old⟩ := mem_ro _ hr
  rw [e]
  refine ⟨fun y v hv => ?_, update_self ..⟩
  by_cases hy : y = z
  · subst hy; rw [update_self, old v hv]
  · rwa [update_of_ne hy]
theorem Grown.run {α : Type} (p : Views.O Y.St α) (T : Seen Y) : ∀ r ∈ (lawWith (Common.ro Views.Point.law) p T).support, Grown T r.2 :=
  lawWith_inv (h := Common.ro Views.Point.law) (Inv := Grown T) (fun _ _ hs _ hr => hs.trans (Grown.ro hr).1) p fun _ _ e => e

/-! ## Runs of the reduction on tables drawn as they are read -/
section Goes
variable (a : Rho × Mat) (k : Pairs Y) {α β : Type}
/-- Each run of p from the table T ends with a result and a table that meet Q. -/
def Goes (p : Below Y α) (T : Seen Y) (Q : α → Seen Y → Prop) : Prop :=
  ∀ m, ∀ r ∈ (lawWith (ro Views.Point.law) (p.serve (under a k) m) T).support, Q r.1.1 r.2
variable {a k} {T : Seen Y} {Q : α → Seen Y → Prop}
theorem Goes.pure {v : α} (h : Q v T) : Goes a k (pure v) T Q := fun m r hr => by
  rw [serve_pure, mem_lawWith_pure] at hr; subst hr; exact h
theorem Goes.bind {p : Below Y β} {f : β → Below Y α} (h : Goes a k p T fun b T' => Goes a k (f b) T' Q) :
    Goes a k (p >>= f) T Q := fun m r hr => by
  rw [serve_seq, mem_lawWith_seq] at hr
  obtain ⟨x, hx, hr⟩ := hr
  exact h m x hx _ r hr
theorem Goes.map {p : Below Y β} {f : β → α} (h : Goes a k p T fun b => Q (f b)) : Goes a k (f <$> p) T Q := fun m r hr => by
  rw [serve_map, mem_lawWith_map] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  exact h m x hx
theorem Goes.any {p : Below Y α} (h : ∀ b T', Grown T T' → Q b T') : Goes a k p T Q := fun _ r hr => h _ _ (Grown.run _ T r hr)
theorem Goes.ite {c : Prop} [Decidable c] {p p' : Below Y α} (h : Goes a k p T Q) (h' : Goes a k p' T Q) :
    Goes a k (if c then p else p') T Q := by split <;> assumption
theorem Goes.point {y : Views.Move Y.St} {z : Views.Point Y.St} {Q : y.Reply → Seen Y → Prop} (f : z.Ans → y.Reply)
    (e : ∀ m, Views.step Y.St a y m = (fun v => (f v, m)) <$> call z) (h : ∀ v T', Grown T T' → T' z = some v → Q (f v) T') :
    Goes a k (ask y) T Q := fun m r hr => by
  rw [ask, serve_call] at hr
  have hr : r ∈ (lawWith (ro Views.Point.law) (Views.step Y.St a y m) T).support := hr
  rw [e, mem_lawWith_map, lawWith_call] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  exact h _ _ (Grown.ro hx).1 (Grown.ro hx).2
theorem Goes.askG {z : Views.GIn Y.St} {Q : z.Ans → Seen Y → Prop} (h : ∀ v T', Grown T T' → T' (.g z) = some v → Q v T') :
    Goes a k (askG z) T Q := Goes.point (y := .oracle z) (z := .g z) id (fun _ => rfl) h
theorem Goes.askH {b : Bytes} {Q : Out → Seen Y → Prop} (h : ∀ v T', Grown T T' → T' (.h b) = some v → Q v T') :
    Goes a k (askH b) T Q := Goes.point (y := .hash b) (z := .h b) id (fun _ => rfl) h
theorem Goes.digest {pk : PK} {M : Bytes} {Q : Bytes → Seen Y → Prop}
    (h : ∀ o o' T', Grown T T' → T' (.h (take 64 o ++ M)) = some o' → Q (take 64 o') T') :
    Goes a k (Common.digest Code.askH pk M) T Q :=
  .bind (.any fun o _ g => .bind (.askH fun o' _ g' e => .pure (h o o' _ (g.trans g') e)))
theorem Goes.verifyAll {m list who body} {t : Notes Y} {Q : Prop × Notes Y → Seen Y → Prop}
    (h : ∀ ok f T', Grown T T' → Q (ok, { t with forged := f }) T') : Goes a k (verifyAll a m list who body t) T Q :=
  .bind (.any fun _ _ g => .pure (h _ _ _ g))
end Goes

/-! ## The invariant -/
/-- The 64 bytes that an answer gives to a mark. The other points keep their names, so they meet nothing. -/
def markOf : (z : Views.Point Y.St) → z.Ans → Bytes ⊕ Views.Point Y.St
  | .h _, o => .inl (take 64 o)
  | .g (.digest _), d => .inl (.ofFn d)
  | .g z, _ => .inr (.g z)
def Collide (T : Seen Y) : Prop := ∃ z z' v v', z ≠ z' ∧ T z = some v ∧ T z' = some v' ∧ markOf z v = markOf z' v'
/-- The table gives the mark b at some point. -/
def Named (T : Seen Y) (b : Bytes) : Prop := ∃ z v, T z = some v ∧ markOf z v = .inl b
theorem Named.mono {T T' : Seen Y} {b} (h : Named T b) (g : Grown T T') : Named T' b := let ⟨z, v, e, r⟩ := h; ⟨z, v, g z v e, r⟩
/-- The table holds v at the point of the message M: its digest, or a message representative that ends in M. -/
def Tied (T : Seen Y) (tab : Bytes) (final : Bool) (M v : Bytes) : Prop := ∃ z w, T z = some w ∧ markOf z w = .inl v ∧
  ∃ pre : Bytes, pre.length = 114 ∧ z = if final then .h (pre ++ M) else .g (.digest (tab ++ M))
theorem Tied.mono {T T' : Seen Y} {tab final M v} (h : Tied T tab final M v) (g : Grown T T') : Tied T' tab final M v :=
  let ⟨z, w, e, r⟩ := h; ⟨z, w, g z w e, r⟩
theorem Tied.named {T : Seen Y} {tab final M v} (h : Tied T tab final M v) : Named T v := let ⟨z, w, e, f, _⟩ := h; ⟨z, w, e, f⟩
theorem Tied.collide {T : Seen Y} {tab final M M' v} (h : Tied T tab final M v) (h' : Tied T tab final M' v) (ne : M ≠ M') :
    Collide T := by
  obtain ⟨z, w, e, f, pre, l, hz⟩ := h
  obtain ⟨z', w', e', f', pre', l', hz'⟩ := h'
  refine ⟨z, z', w, w', fun q => ne ?_, e, e', f.trans f'.symm⟩
  have q := hz.symm.trans (q.trans hz')
  cases final
  · simpa using q
  · exact (List.append_inj (by simpa using q) (l.trans l'.symm)).2
omit [Lock] in
theorem mark_ok {l l' : List Bytes} {p : ℕ} {v : Bytes} (h : mark l p v = .ok l') :
    (l[p]! = zeros 64 ∨ l[p]! = v) ∧ l'[p]! = v ∧ ∀ u ≠ p, l'[u]! = l[u]! := by
  unfold mark at h
  split_ifs at h with c
  cases h
  have c : l[p]! = zeros 64 ∨ l[p]! = v := by tauto
  refine ⟨c, ?_, fun u hu => by simp [List.getElem?_set_ne hu.symm]⟩
  by_cases hp : p < l.length
  · simp [hp]
  · rw [List.set_eq_of_length_le (by omega)]
    refine c.resolve_left ?_
    rw [getElem!_neg l p hp]; exact fun e => by cases e
/-- Each vote that was sent has its value in the table, and its mark stands unless the value is zero. -/
def Marked (T : Seen Y) (n : Note Y) : Prop := ∀ b p, ∀ u ∈ n.sent b p,
  (u.2.1 = zeros 64 ∨ (n.marks b)[p]! = u.2.1) ∧ Tied T n.T.tab b u.1 u.2.1
theorem Marked.mark {T : Seen Y} {n : Note Y} (h : Marked T n) {b p v l} (e : mark (n.marks b) p v = .ok l) :
    Marked T { n with marks := update n.marks b l } := fun b' p' u hu => by
  obtain ⟨old, new, rest⟩ := mark_ok e
  refine ⟨?_, (h b' p' u hu).2⟩
  have := (h b' p' u hu).1
  by_cases hb : b' = b
  · subst hb
    simp only [update_self]
    by_cases hp : p' = p
    · subst hp; grind
    · rwa [rest p' hp]
  · simpa only [update_of_ne hb] using this
theorem Marked.send {T : Seen Y} {n : Note Y} (h : Marked T n) {b p M v vote} (e : (n.marks b)[p]! = v) (tied : Tied T n.T.tab b M v) :
    Marked T { n with sent := update n.sent b (update (n.sent b) p (some (M, v, vote))) } := fun b' p' u hu => by
  by_cases hb : b' = b
  · subst hb
    by_cases hp : p' = p
    · subst hp
      obtain rfl : (M, v, vote) = u := by simpa using hu
      exact ⟨.inr e, tied⟩
    · exact h b' p' u (by simpa [update_of_ne hp] using hu)
  · exact h b' p' u (by simpa [update_of_ne hb] using hu)
/-- A meeting shows a collision or a mark of all zeros or all ones, and all notes are tied to the table. -/
def Kept (t : Notes Y) (T : Seen Y) : Prop :=
  (t.met → Collide T ∨ Named T (zeros 64) ∨ Named T plain) ∧ ∀ i, ∀ n ∈ t.held i, Marked T n
theorem Kept.mono {t : Notes Y} {T T' : Seen Y} (h : Kept t T) (g : Grown T T') : Kept t T' :=
  ⟨fun m => (h.1 m).imp (fun ⟨z, z', v, v', ne, e, e', r⟩ => ⟨z, z', v, v', ne, g _ _ e, g _ _ e', r⟩)
    (.imp (·.mono g) (·.mono g)), fun i n hn b p u hu => ⟨(h.2 i n hn b p u hu).1, (h.2 i n hn b p u hu).2.mono g⟩⟩
theorem Kept.set {t : Notes Y} {T : Seen Y} (h : Kept t T) (i : Party Y) {n : Note Y} (hn : Marked T n) :
    Kept { t with held := update t.held i (some n) } T := ⟨h.1, fun j n' e => by
  by_cases hj : j = i
  · subst hj
    obtain rfl : n = n' := by simpa using e
    exact hn
  · exact h.2 j n' (by simpa [update_of_ne hj] using e)⟩

variable {a : Rho × Mat} {k : Pairs Y} {t : Notes Y} {T : Seen Y}
theorem Kept.askSign (h : Kept t T) (i b reply) : Goes a k (askSign i b reply t) T fun r => Kept r.2 :=
  .map (.any fun _ _ g => h.mono g)
theorem Kept.cast (h : Kept t T) {i n final p M v first send} (hn : t.held i = some n) (tied : Tied T n.T.tab final M v)
    (hs : ∀ u t T, Kept t T → Goes a k (send u t) T fun r => Kept r.2) :
    Goes a k (cast i n final p M v t first send) T fun r => Kept r.2 := by
  unfold Code.cast
  split
  · exact .pure h
  · rename_i l e
    split
    · rename_i u hu
      split_ifs with same
      · exact hs _ _ _ h
      · refine .pure ⟨fun _ => ?_, h.2⟩
        obtain ⟨old, was⟩ := h.2 i n hn final p u hu
        by_cases zero : u.2.1 = zeros 64
        · exact .inr (.inl (zero ▸ was.named))
        · have ev : u.2.1 = v := by have := (mark_ok e).1; grind
          exact .inl (was.collide (ev ▸ tied) fun q => same (by rw [q, ev]))
    · split_ifs with ones
      · refine .pure ⟨fun _ => .inr (.inr ?_), h.2⟩
        have ev : plain = v := (ones ▸ (mark_ok e).1).resolve_left (by decide)
        exact ev ▸ tied.named
      · refine .bind (.any fun vote T' g => hs _ _ _ ((h.mono g).set i ?_))
        exact (((h.mono g).2 i n hn).mark e).send (by simpa using (mark_ok e).2.1) (tied.mono g)
theorem Kept.relay (h : Kept t T) (base pub) (y : Move Y) : Goes a k (relay base a pub y t) T fun r => Kept r.2 := by
  rcases y with (b | z) | _ | _ | _ | _ | ⟨i, b, v⟩ | ⟨i, M⟩ | ⟨i, M, b⟩ | ⟨i, final, view⟩ | ⟨i, b⟩
  · exact .map (.any fun _ _ g => h.mono g)
  · exact .map (.any fun _ _ g => h.mono g)
  · exact .map (.any fun y _ g => by cases y <;> exact h.mono g)
  · exact .map (.any fun y _ g => by cases y <;> exact h.mono g)
  · exact .map (.any fun _ _ g => h.mono g)
  · refine .pure ?_
    split_ifs
    · split <;> exact h
    · exact h
  · unfold Code.relay; dsimp only
    split
    · refine .ite ?_ (.pure h)
      split
      · exact .pure h
      · exact .ite (.bind (.any fun _ _ g => .bind (.any fun _ _ g' =>
          ((h.mono (g.trans g')).set i fun _ _ _ hu => by cases hu).askSign _ _ _))) (.pure h)
    · exact .pure h
  · unfold Code.relay; dsimp only
    split
    · rename_i hn
      refine .ite ?_ (.pure h)
      split
      · exact .pure h
      · exact .bind (.askG fun d _ g e => .bind (.any fun _ _ g' => (h.mono (g.trans g')).cast hn
          ⟨_, d, g' _ _ e, rfl, .replicate 114 0, by simp, rfl⟩ fun _ _ _ h => h.askSign _ _ _))
    · exact .pure h
  · unfold Code.relay; dsimp only
    split
    · rename_i hn
      refine .ite ?_ (.pure h)
      split
      · refine .bind (.any fun _ _ g₁ => .bind (.any fun _ _ g₂ => .bind (.verifyAll fun _ f T' g₃ => ?_)))
        have h : Kept { t with forged := f } T' := h.mono (g₁.trans (g₂.trans g₃))
        refine .ite (.pure h) (.ite (.pure h) (.ite (.pure h) ?_))
        split
        · exact .pure h
        · refine .bind (.any fun salt _ g₄ => .bind (.digest fun o o' _ g₅ e => .bind (.any fun _ _ g₆ => ?_)))
          exact (h.mono (g₄.trans (g₅.trans g₆))).cast hn ⟨_, o', g₆ _ _ e, rfl, take 64 o ++ ([0, 0] ++ .ofFn salt),
            by rw [List.length_append, length_take (by norm_num), List.length_append, List.length_ofFn]; rfl,
            by simp only [Core.formatted, List.append_assoc, if_true]⟩ fun _ _ _ h => .pure h
      · exact .pure h
    · exact .pure h
  · refine .pure ?_
    split
    · rename_i n hn
      split
      · exact h
      · split
        · exact h
        · rename_i e
          split_ifs with sent
          · refine ⟨fun _ => .inr ?_, h.2⟩
            obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 sent
            obtain ⟨old, was⟩ := h.2 i n hn final _ u hu
            have : u.2.1 = zeros 64 ∨ u.2.1 = plain := by have := (mark_ok e).1; grind
            rcases this with q | q
            exacts [.inl (q ▸ was.named), .inr (q ▸ was.named)]
          · exact h.set i ((h.2 i n hn).mark e)
    · exact h
  · exact .ite (h.askSign _ _ _) (.pure h)
theorem Kept.serve {α : Type} (base pub) (p : Prog (Move Y) Move.Reply α) (h : Kept t T) :
    Goes a k (p.serve (Code.relay base a pub) t) T fun r => Kept r.2 := by
  induction p using Prog.induction_do generalizing t T with
  | hp v => exact .pure h
  | hs β l f ih => rw [serve_seq, serve_sample]; exact .bind (.map (.any fun b _ g => ih b (h.mono g)))
  | hc x f ih => rw [serve_seq, serve_call]; exact .bind fun m r hr => ih _ (h.relay base pub x m r hr)
theorem kept_run (base pub) (A : Adversary Y) (T : Seen Y) : Goes a k (run base a pub A) T fun r => Kept r.2 := by
  refine .bind fun m r hr => ?_
  have h := Kept.serve base pub _ ⟨False.elim, fun _ _ e => by cases e⟩ m r hr
  dsimp only
  split
  · exact .ite (.pure h) (.map (.verifyAll fun _ _ _ g => h.mono g))
  · exact .pure h

end Refine.Freshet.Code
