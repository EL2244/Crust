import Ml87.Glaze.Centred.Proof.Plants.FoldsTie
-- A copy of `Glaze.Centred.Proof.Plants.FoldsKeys` at the constants of ML-DSA-87.
/-! # The last coin on a name, and the first opening -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Folding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} {n : Numbers} {Qr : ℕ}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ} {m : Mach π D R} {b b' : Safe π Γ R₀} {g : Lab Γ π R} {i : Party Γ.ρ} {run : ℕ} {s : Kept π Γ.ρ}

theorem write_le (y : Ora₅ π Γ.ρ) (v : y.Ans) (t : Tie m b g) (e : ¬ Lasts y) :
    Below D test C n Qr z u X (write y v) b (pure ()) fun _ b' _ => Tie m b' (g.write y v) ∧ Still b b' := put_le.mono fun _ _ _ x => by
  have k : Still b (b.1, written (update (fun _ => none) y (some v)) b.2) := ⟨rfl, keeps_written (fun y' c => update_of_ne (fun h : y' = y => e (h ▸ c)) ..) _⟩
  refine x ▸ ⟨t.retable k fun y' => ?_, k⟩
  by_cases c : y' = y
  · subst c; simp [written]
  · simp [written, update_of_ne c, t.table]
theorem numbering_le (t : Tie m b g) {sid cms} (same : ∀ l, ∀ y ∈ m.opened sid l, y.2.cms = cms) : Below D test C n Qr z u X (numbering C U 7 X sid cms m) b
    (if h : (∀ l ∉ C, g.opened sid l ≠ none) ∧ g.number sid = none ∧ g.count < R then
      plant C U sid (shows C U X ⟨g.count, h.2.2⟩) { g with count := g.count + 1, number := update g.number sid (some ⟨g.count, h.2.2⟩) } else pure g)
    fun m' b' g' => Tie m' b' g' ∧ Still b b' := by
  have full : m.Full C sid cms ↔ ∀ l ∉ C, g.opened sid l ≠ none := forall₂_congr fun l _ => by
    have := same l; rw [t.opened] at this ⊢
    revert this; cases g.opened sid l
    exacts [by simp, fun h => ⟨fun _ => by simp, fun _ => ⟨_, rfl, h _ rfl⟩⟩]
  obtain ⟨T, reg, sg, op, count, number, parts, agreed, keyed⟩ := g
  obtain rfl : count = m.count := t.count
  obtain rfl : number = m.number := t.number
  simp only [numbering, full]
  split
  swap
  · exact .pure ⟨t, .refl⟩
  rename_i h
  have coins : (fun l => (m.opened sid l).elim ((anyOf fun c => ∃ y ∈ (anyOf (· ∈ univ \ C)).bind fun l => (m.opened sid l).map fun y => (l, y.2),
      shown b.2 (.coin l c) = some (y.2.cms l)).getD 0) (·.1)) =
      fun l => (op sid l).elim ((anyOf fun c => ∃ y ∈ (anyOf (· ∈ univ \ C)).bind (op sid), T (.coin l c) = some (y.2.cms l)).getD 0) (·.1) := funext fun l => by
    have e (c) : shown b.2 (.coin l c) = T (.coin l c) := t.table _
    have o (l) : m.opened sid l = (op sid l).map fun y => (y.1, blank y.2) := t.opened sid l
    simp only [e, o]
    rcases op sid l with _ | y
    · rcases anyOf (· ∈ univ \ C) with _ | l
      · simp
      · rcases e : op sid l with _ | y <;> simp [e, blank, Kept.fill]
    · rfl
  simp only [Nat.reduceLeDiff, if_true, plant, Lab.run]
  refine .left (peek_le.mono ?_)
  rintro _ _ _ ⟨rfl, rfl⟩
  rw [coins]
  refine .draw _ fun salt => (Le.across (P := fun _ => Eq) (I := fun b' g' => b'.1 = b.1 ∧ Alike
    ⟨T, reg, sg, op, m.count + 1, update m.number sid (some ⟨m.count, h.2.2⟩), parts, agreed, keyed⟩ b.2 b'.2 g') (fun G b' g' a => ?_) ⟨rfl, t.table, rfl, fun _ _ h => h⟩).bind ?_
  · split
    · exact .pure ⟨rfl, a⟩
    rcases anyOf (· ∈ G \ C) with _ | l
    · exact .pure ⟨rfl, a⟩
    simp only [Option.bind_some, show m.opened sid l = (op sid l).map fun y => (y.1, blank y.2) from t.opened sid l]
    rcases e : op sid l with _ | y
    · exact .pure ⟨rfl, a⟩
    simp only [Option.map_some, Option.elim_some, serve_map, serve_call]
    exact (root_le G ((t.roots _ _ _ e).still ⟨a.1, a.2.2.2.keeps⟩) a.2).map fun _ _ _ x => ⟨by rw [x.1], x.2.1.trans a.1, x.2.2⟩
  rintro root b' ⟨root', g'⟩ ⟨e, e', a⟩
  obtain rfl : root = root' := funext e
  rw [← bind_pure_comp]
  refine .left (put_le.mono ?_)
  rintro _ _ _ rfl
  refine .pure ?_
  refine (and_iff_right_of_imp fun k => ?_).2 ?_
  swap
  · exact Still.trans (b' := b') ⟨e', a.2.2.keeps⟩ ⟨rfl, keeps_written (fun y c => by cases y <;> first | rfl | cases c) _⟩
  rw [show g' = _ from a.2.1]
  refine ⟨fun y => ?_, t.2, t.3, t.4, rfl, rfl, t.7, t.8, t.9, fun _ _ _ h => (t.roots _ _ _ h).still k, fun _ _ h => k.2 _ _ trivial (t.record _ _ h)⟩
  exact congrArg₂ Option.or (by cases y <;> rfl) (a.1 y)
theorem does_coin (ok : Ok C (m, b) g) {r} (bl : blank r = r) (root : Rooted b.1 b.2 i r.cm r.sid s.seeds s.roots) :
    Does test C U n Qr z u X i run (act (.coin r)) (m, b) s g (Quiet b s) :=
  quiet (y := .coin (s.fill r)) (f := id) ok rfl fun al => by
    simp only [acting, pretend₅, Nat.reduceLeDiff, if_true, pure_bind]
    refine .draw _ fun c => .left ((write_le (.coin i c) r.cm ok.1 id).mono fun _ b' _ x => .left (stopIf_le.mono ?_))
    rintro _ _ _ ⟨-, rfl⟩
    have t := x.1
    have := numbering_le (test := test) (C := C) (U := U) (n := n) (Qr := Qr) (z := z) (u := u) (X := X) (b := b') (sid := r.sid) (cms := r.cms)
      (m := { m with opened := update m.opened r.sid (update (m.opened r.sid) i (some (c, r))) })
      (g := { g.write (.coin i c) r.cm with opened := update g.opened r.sid (update (g.opened r.sid) i (some (c, s.fill r))) })
      ⟨t.1, t.2, t.3, fun sid l => ?_, t.5, t.6, t.7, t.8, t.9, fun sid l y e => ?_, t.11⟩ fun l y e => ?_
    · split
      · next h =>
        rw [dif_pos (by exact h)] at this
        exact this.map fun _ _ _ y => ⟨y.1.after _ _ nofun, rfl, x.2.trans y.2⟩
      · next h =>
        rw [dif_neg (by exact h)] at this
        exact this.map (f' := (c, ·)) fun _ _ _ y => ⟨y.1.after _ _ nofun, rfl, x.2.trans y.2⟩
    · have := ok.1.opened
      by_cases e : sid = r.sid <;> by_cases e' : l = i <;> simp_all [show blank (s.fill r) = blank r from rfl]
    · by_cases e₁ : sid = r.sid
      · subst e₁
        by_cases e₂ : l = i
        · subst e₂; simp only [update_self, Option.some.injEq] at e; subst e; exact root.still x.2
        · exact t.roots _ _ _ (by simpa [update_of_ne e₂, Lab.write] using e)
      · exact t.roots _ _ _ (by simpa [update_of_ne e₁, Lab.write] using e)
    · by_cases e₂ : l = i
      · subst e₂; simp only [update_self, Option.mem_def, Option.some.injEq] at e; rw [← e]
      · exact al.2.2.2.2.2 l y (by simpa [update_of_ne e₂] using e)
theorem naming_le (t : Tie m b g) {r : Run π Γ.ρ} {k ops} {root : Party Γ.ρ → Party Γ.ρ → Dig}
    (roots : ∀ l ∉ C, ∃ seeds, Rooted b.1 b.2 l ((m.owner (r.sid, l)).getD 0) r.sid seeds (root l)) (e : m.ops C r.sid = ops) :
    Below D test C n Qr z u X (naming C U 7 X r k m) b (do
      let e := shows C U X k
      let some (u, t) := outcome e.1.2 ops | pure g
      let (kid, g) ← Lab.run (do call (Ora₅.id ⟨r.sid, ← call (Ora₅.list r.sid r.coms), r.salt, e.1.1, u, t⟩)) g
      pure { g with
        keyed := update g.keyed kid (some k)
        table z := Option.or (match z with
          | .pair kid' G x => (anyOf fun p : Party Γ.ρ × Party Γ.ρ => kid' = kid ∧ p.1 ∉ C ∧ p.2 ∈ C ∧ G = {p.1, p.2} ∧ x = root p.1 p.2).bind fun p =>
              (e.2.2 p.2).map (·.2 p.1)
          | _ => none) (g.table z) }) fun m' b' g' => Tie m' b' g' ∧ Still b b' := by
  simp only [naming, e, Lab.run, stopIf, Nat.reduceEqDiff, false_and, if_false, pure_bind]
  rcases outcome (shows C U X k).1.2 ops with _ | ⟨v, x⟩
  · exact .pure ⟨t, .refl⟩
  simp only [serve_seq, serve_call, bind_assoc]
  refine (pub_le _ t.alike).bind ?_
  rintro lst b₁ ⟨_, g₁⟩ ⟨rfl, a₁, -⟩
  refine (pub_le _ a₁.2).bind ?_
  rintro kid b₂ ⟨_, g₂⟩ ⟨rfl, a₂, -⟩
  obtain ⟨t₂, k₂⟩ := t.read (a₂.1.trans a₁.1) a₂.2
  refine .left (stopIf_le.mono ?_)
  rintro _ _ _ ⟨-, rfl⟩
  refine .left ((Le.acrossL (P := fun p x => p.1 ∉ C → p.2 ∈ C → x = root p.1 p.2) (J := (b₂ = ·)) ?_ rfl).mono ?_)
  · rintro p _ rfl
    split
    · next c => obtain ⟨seeds, h⟩ := roots p.1 c.1; exact (reroot (h.still k₂) p.2 rfl).mono fun _ _ _ x => ⟨fun _ _ => x.1, x.2⟩
    · next c => exact .pure ⟨fun a b => (c ⟨a, b⟩).elim, rfl⟩
  rintro root' _ _ ⟨e', rfl⟩
  refine .left (put_le.mono ?_)
  rintro _ _ _ rfl
  have k₃ : Still b₂ (b₂.1, written (paired C kid (shows C U X k) root') b₂.2) := ⟨rfl, keeps_written (fun y c => by cases y <;> first | rfl | cases c) _⟩
  refine .pure ⟨⟨fun y => ?_, t₂.2, t₂.3, t₂.4, t₂.5, t₂.6, t₂.7, t₂.8, by rw [t₂.9], fun _ _ _ h => (t₂.roots _ _ _ h).still k₃,
    fun _ _ h => k₃.2 _ _ trivial (t₂.record _ _ h)⟩, k₂.trans k₃⟩
  refine congrArg₂ Option.or ?_ (t₂.table y)
  cases y <;> try rfl
  simp only [paired]
  exact congrArg (Option.bind · _) (congrArg anyOf (funext fun p => propext
    (and_congr_right fun _ => and_congr_right fun a => and_congr_right fun c => by rw [e' p a c])))
theorem shift_le {k : Fin R} {w w' : Pair} (e : w = w') : Below (α := Option (Input (signing D).scheme)) (β := Option (Input (signing D).scheme)) D test C n Qr z u X
    (move k (.inr w)) b (moveAt k (.inr w')) fun a b' c => a = c ∧ b = b' := e ▸ offer_le _
attribute [local irreducible] outcome atZero given known in
theorem fixing_le (ok : Ok C (m, b) g) {r k} (num : m.number r.sid = some k) : Below D test C n Qr z u X (fixing C U 7 X r m) b
    (openings C U (s.fill r) k (shows C U X k) g) fun m' b' g' => Tie m' b' g' ∧ Still b b' := by
  have roots (l) (h : l ∉ C) : ∃ seeds, Rooted b.1 b.2 l ((m.owner (r.sid, l)).getD 0) r.sid seeds fun j => (g.opened r.sid l).elim 0 (·.2.roots j) := by
    have := (ok.2.1.number _ _ num).2.1 l h
    rw [ok.1.opened] at this
    obtain ⟨y, e⟩ : ∃ y, g.opened r.sid l = some y := by cases h : g.opened r.sid l <;> simp_all
    have o : m.owner (r.sid, l) = _ := (ok.2.1.opened r.sid l (y.1, blank y.2) (by rw [ok.1.opened, e]; rfl)).2.1
    exact ⟨_, by rw [o, e]; exact ok.1.roots _ _ _ e⟩
  have sh (l x) : shown b.2 (.commit r.sid l x) = g.table (.commit r.sid l x) := ok.1.table _
  simp only [fixing, openings, Nat.reduceLeDiff, Nat.reduceEqDiff, if_true, if_false, num, Lab.run, Kept.fill, decide_false, pure_bind]
  refine .left (peek_le.mono ?_)
  rintro _ _ _ ⟨rfl, rfl⟩
  simp +contextual only [sh, if_true]
  refine (Le.across (P := fun _ => Eq) (I := fun b' g' => b'.1 = b.1 ∧ Alike g b.2 b'.2 g') (fun p b' g' a => ?_) ⟨rfl, ok.1.alike⟩).bind ?_
  · split
    · next c =>
      obtain ⟨seeds, h⟩ := roots p.1 c.1
      rw [fetch, if_neg (show ¬ Disjoint (Use.mask r.salt {p.1, p.2}).group C from fun d => disjoint_left.1 d (show p.2 ∈ {p.1, p.2} by simp) c.2.1), serve_call]
      refine .left ((reroot (h.still ⟨a.1, a.2.2.2.keeps⟩) p.2 rfl).mono ?_)
      rintro _ _ _ ⟨rfl, rfl⟩
      exact (pub_le (.mask r.salt {p.1, p.2} _) a.2).mono fun _ _ _ x => ⟨x.1, x.2.1.1.trans a.1, x.2.1.2⟩
    · exact .pure ⟨rfl, a⟩
  rintro mask b' ⟨mask', g'⟩ ⟨e, e', a⟩
  obtain rfl : mask = mask' := funext e
  dsimp only
  obtain ⟨t, k⟩ := ok.1.read e' a
  refine (shift_le (by simp +contextual only [sh, if_true])).bind ?_
  rintro y _ _ ⟨rfl, rfl⟩
  refine .left (stopIf_le.mono ?_)
  rintro _ _ _ ⟨-, rfl⟩
  refine .draw _ fun parts => Le.mono (naming_le (root := fun l j => (g.opened r.sid l).elim 0 (·.2.roots j)) ?_ ?_ ?_) fun _ _ _ x => ⟨x.1, k.trans x.2⟩
  · exact ⟨t.1, t.2, t.3, t.4, t.5, t.6, congrArg (update · _ _) t.parts, t.8, t.9, t.10, t.11⟩
  · exact fun l h => (roots l h).imp fun _ h => h.still k
  · funext l
    simp only [Mach.ops, update_self, Option.elim_some]
    split <;> rfl
theorem does_open (ok : Ok C (m, b) g) (r) : Does test C U n Qr z u X i run (act (.open r)) (m, b) s g (Quiet b s) :=
  quiet (y := .open (s.fill r)) (f := id) ok rfl fun al => by
    obtain ⟨k, num⟩ := Option.ne_none_iff_exists'.1 (ok.2.1.seed r.sid (by rw [al.2.2.1.2]; simp))
    have num' : g.number (s.fill r).sid = some k := ok.1.number ▸ num
    simp only [acting, pretend₅, Nat.reduceLeDiff, if_false, num']
    have tail {m' : Mach π D R} {b' g'} (x : Tie m' b' g' ∧ Still b b') : Below D test C n Qr z u X (do
        let f ← sample (Common.unif B32); let y := (m'.parts r.sid).elim 0 (· i)
        (fun _ => ((y.1, y.2, f), m')) <$> write (.commit r.sid i (y.1, y.2, f)) r.com) b' (do
        let f ← sample (Common.unif B32); let y := (g'.parts r.sid).elim 0 (· i)
        pure ((y.1, y.2, f), g'.write (.commit r.sid i (y.1, y.2, f)) r.com))
        fun y b' c => Tie (y.2.after C (.act i run (.open r)) y.1) b' c.2 ∧ y.1 = c.1 ∧ Still b b' := by
      rw [x.1.parts]
      refine .draw _ fun f => ?_
      rw [← bind_pure_comp]
      exact .left ((write_le _ _ x.1 id).mono fun _ _ _ y => .pure ⟨y.1.after _ _ nofun, rfl, x.2.trans y.2⟩)
    have e : g.parts (s.fill r).sid = none ↔ m.echo r.sid = none := by rw [ok.1.parts]; exact (ok.2.1.echo r.sid).1.symm
    simp only [e]
    split
    · exact (fixing_le ok num).bind fun _ _ _ => tail
    · exact tail ⟨ok.1, .refl⟩

end Glaze.Game.Generated.Plants.Folding
