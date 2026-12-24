import Glaze.Game.Quantum.Proof.Pool.TiedLinks
/-! # Step 5 of a pool on both sides -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (Stays coin sec toss oracle mid pooling triple Triple)
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
  {i : Party Γ.ρ} {run : ℕ} {id : B32} {d : τ}
namespace Links
variable (g C K) in
/-- The difference of the pads on check shares that party `i` shares with each cheater. -/
def slant (id : B32) (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (v : Dig) (l : Party Γ.ρ) : Ext := if l ∈ S ∩ C then
  g.mine (.checkPad (pairKey K l i) id v (min i l) (max i l)) - g.extra (.pub (.checkPad (pairKey K l i) id v (min i l) (max i l))) else 0
theorem law_lag {b : Bureau Γ} (e : b.K = K) (p : Seat Γ) (x) (f : Ext → Coded Γ (Full V) α) :
    lawWith (deskL g D) (lift ((kit₂ C).lag i id p x b) >>= f) (d, ()) =
      lawWith (deskL g D) (f (signed p.set i (slant g C K id p.set i (Lists.viewOf b.toLists id p.set p.size p.seed p.lines p.links x)))) (d, ()) := by
  subst e
  have a : Gives g.host (· = ()) ((kit₂ C).lag i id p x b)
      (signed p.set i (slant g C b.K id p.set i (Lists.viewOf b.toLists id p.set p.size p.seed p.lines p.links x))) := by
    refine Gives.map (Gives.members fun l _ => ?_) _
    exact (Gives.of_law (law_floor _)).seq (Gives.seq (Gives.of_law (law_extra (.pub _))) (.pure _))
  rw [lawWith_seq, law_liftL, a.law, PMF.pure_map, PMF.pure_bind]
theorem gives_slant {c : Clerk Γ} (pair : ∀ l ∈ C, ∀ i, c.pair l i = pairKey K l i) (S v) {s : Hall Γ} :
    Gives (deskR g C K k D Qa Qs Qr) (· = (d, s, ())) (forMembers (S ∩ C) 0 fun l => excess (.checkPad (c.pair l i) id v (min i l) (max i l)))
      (slant g C K id S i v) := .members fun l hl => by rw [pair l (mem_inter.1 hl).2]; exact gives_excess rfl
theorem signed_slant (hi : i ∉ C) (S v) (a : Party Γ.ρ → Ext) :
    (signed S i fun l => if l ∈ S.erase i then if i ∉ C ∧ l ∉ C then a l else g.extra (.pub (.checkPad (pairKey K i l) id v (min i l) (max i l))) else 0) =
      (signed S i fun l => if l ∈ S.erase i then if i ∉ C ∧ l ∉ C then a l else g.mine (.checkPad (pairKey K i l) id v (min i l) (max i l)) else 0) -
        signed S i (slant g C K id S i v) := by
  unfold signed slant
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l hl => ?_
  simp only [if_pos hl, mem_inter, mem_of_mem_erase hl, true_and, hi, not_false_eq_true]
  rw [pairKey_comm l i]
  by_cases u : l ∈ C <;> simp only [u, not_true_eq_false, not_false_eq_true, if_true, if_false] <;> split_ifs <;> abel
end Links
open Links
theorem stepped_pool5 (x) : Stepped g C K k D Qa Qs Qr (.step i run (.inr (.pool5 id x))) := by
  refine stepped_pool rfl (fun _ e => nomatch e) fun w c s d q p p' a e₁ e₂ z one ec f => ?_
  have B := a.core
  rw [Kit.middle, e₁, Option.elim_some, clerkPool, Clerk.before]
  dsimp only
  by_cases four : p.step = 4
  swap
  · rw [if_neg four, if_neg (by rw [f.step]; omega)]
    exact .pure fun _ => ⟨rfl, rfl, .refl _, B, a.owed⟩
  have two : 2 ≤ p.step := by omega
  rw [if_pos four, if_pos (by rw [f.step]; omega), law_lag B.keys, ← B.lists]
  generalize eσ : signed (α := Ext) p.set i _ = σ
  rw [law_throughPool σ _ z.honest e₁ B.tr, pooling, lawWith_seq, PMF.map_bind, bind_map_left, lawWith_seq, f.set, f.lines]
  refine (looks B.lists 1 p.set (fun l => (0, x l)) _ s).bind (fun r h y hy => ?_) ?_
  · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact lawWith_inv (stays_low σ) _ h v hv
  rintro ⟨cms, _, b₁, _⟩ ⟨ok, d₁, _⟩ - ⟨⟨rfl, m, rfl⟩, rfl, fit, fine⟩
  dsimp only at fit fine m ⊢
  by_cases pass : ok
  swap
  · rw [if_neg pass, if_neg fun v => pass (fit.2 v.2), lawWith_pure, PMF.pure_map]
    exact .pure fun _ => ⟨rfl, rfl, .refl _, noted B m, a.owed⟩
  obtain ⟨kn, y, sec, ey⟩ := known B.marks z two (kind := 1) (by decide) (x := x) fun l hl => by
    have := fine l hl; rwa [fit.1 pass l hl, ← B.lists] at this
  obtain ⟨sd, wr, vw⟩ := B.checked i id p e₁ four.ge y sec
  rw [onSet_congr fun l hl => by rw [ey l hl]] at wr
  obtain ⟨view, wv⟩ := Option.ne_none_iff_exists'.1 vw
  obtain ⟨-, tb, n, sz, outs⟩ := B.pages.check _ _ _ _ wr
  obtain ⟨q₀, ec₀, set₀, size₀, taken, mem, -⟩ := z.coins
  obtain rfl : p.size = n := by rw [sizeOf', ec₀, Option.map_some, ← size₀] at sz; exact Option.some.inj sz
  have ww (j) (hj : j < p.size) : c.written (.weights sd j) = some ((c.written (.weights sd j)).getD 0) := by
    obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 (outs j hj); rw [e]; rfl
  have seen : Lists.viewOf c.toLists id p.set p.size p.seed p.lines p.links x = view := by
    unfold Lists.viewOf; erw [wr]; exact congrArg (·.getD 0) wv
  have none₂ : c.made (2, id, i) = none := by
    by_contra e
    obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨-, -, -, q', e', five⟩ := B.marks.made _ _ e
    have := five rfl
    rw [← Option.some.inj (ec.symm.trans e'), f.step] at this; omega
  rw [seen] at eσ
  rw [if_pos pass, if_pos ⟨four, fit.1 pass⟩]
  -- the left side
  obtain ⟨⟨_, b₂, _⟩, ⟨rfl, m₂, rfl⟩, l₂⟩ := (gives_writtenL (g := g) (C := C) (D := D) (σ := σ) (co := w.2.2.1) (d := d₁) rfl (B.lists ▸ wr)).then'
    (s := (w.2.2.1, b₁, d₁, ())) ⟨rfl, m, rfl⟩
  obtain ⟨⟨_, b₃, _⟩, ⟨rfl, m₃, rfl⟩, l₃⟩ := (Gives.each fun j : Fin p.size => gives_writtenL (g := g) (C := C) (D := D) (σ := σ) (co := w.2.2.1)
    (b := w.2.2.2) (d := d₁) (z := .weights sd j) (v := (c.written (.weights sd j)).getD 0) rfl (B.lists ▸ ww j j.2)).then'
    (s := (w.2.2.1, b₂, d₁, ())) ⟨rfl, m₂, rfl⟩
  obtain ⟨⟨_, b₄, _⟩, ⟨rfl, m₄, rfl⟩, l₄⟩ := (gives_writtenL (g := g) (C := C) (D := D) (σ := σ) (co := w.2.2.1) (d := d₁) rfl (B.lists ▸ wv)).then'
    (s := (w.2.2.1, b₃, d₁, ())) ⟨rfl, m₃, rfl⟩
  obtain ⟨⟨_, b₅, _⟩, ⟨rfl, m₅, rfl⟩, l₅⟩ := (Gives.members (S := p.set.erase i) (d := 0) fun l hl => gives_checkL (g := g) (C := C) (D := D) (σ := σ)
    (co := w.2.2.1) (d := d₁) B.keys (B.lists ▸ B.pages.checkPad) (ne_of_mem_erase hl).symm id view).then' (s := (w.2.2.1, b₄, d₁, ())) ⟨rfl, m₄, rfl⟩
  rw [l₂, l₃, l₄, l₅, lawWith_seq, law_makeL (by rw [show b₅.toLists = _ from m₅.1, ← B.lists]; exact none₂), PMF.pure_bind, lawWith_pure, PMF.pure_map]
  -- the right side
  obtain ⟨v, gv, ev⟩ := gives_looksR (T := s.2.2.2) B.marks z two (kind := 1) (by decide) kn s.2.2.1
  have ein : (onSet p'.set fun l => ((p'.lines l).2.2, (c.standing (1, id, l) (p.lines l).2.2 (x l)).2)) =
      checkIn c id (onSet p.set fun l => ((p.lines l).2.2, x l)) := funext fun l => by
    unfold checkIn onSet
    rw [z.set]
    split_ifs with hl
    · rw [Option.map_some, standing_eta]; exact congrArg (fun u => some (u, _)) (z.lines two l hl 1 (by decide)).2
    · rfl
  dsimp only
  rw [lawWith_seq, law_passed (x := .pool5 id _) rfl (fun _ e => nomatch e) z.honest e₂ B.tr', pooling]
  erw [gv.then_eq]
  rw [if_pos ⟨z.step.trans four, ev⟩, ein, (gives_writtenR rfl (z.seed ▸ tb)).then_eq,
    (Gives.each fun j : Fin p'.size => gives_writtenR (z := .weights sd j) rfl ((B.pages.under _ (by simp [seedOf])).trans (ww j (z.size ▸ j.2)))).then_eq,
    (gives_writtenR (z := .view p'.seed sd _) rfl ((B.pages.under _ (by simp [seedOf])).trans (by rw [z.seed, z.size, z.links]; exact wv))).then_eq,
    (Gives.members fun l hl => gives_checkR (ne_of_mem_erase hl).symm id view).then_eq, (gives_makeR _ _).then_eq, lawWith_pure, PMF.pure_map, PMF.pure_bind]
  dsimp only
  rw [ec, Option.getD_some, Option.getD_some, Clerk.after, lawWith_map, (gives_slant B.pair _ _).then_eq, lawWith_pure, PMF.pure_map]
  have seen' : Lists.viewOf c.toLists id q.set q.size q.seed q.lines q.links x = view := by rw [f.set, f.size, f.seed, f.lines, f.links]; exact seen
  unfold Lists.viewOf at seen'
  dsimp only
  erw [seen']
  generalize eL : (∑ j : Fin p.size, _ + signed p.set i _ : Ext) = share
  generalize eR : (∑ j : Fin p'.size, _ + signed p'.set i _ : Ext) = share'
  obtain rfl : share - σ = share' := by rw [← eL, ← eR, ← eσ, z.set, signed_slant z.honest, z.trip, z.links, z.size, add_sub_assoc]
  rw [show signed q.set i (slant g C K id q.set i view) = σ by rw [f.set]; exact eσ]
  generalize ev : g.tab ((2, id, i), share - σ, g.salt (2, id, i)) = cm
  refine .pure fun good => ⟨rfl, rfl, .logged _ rfl _, ?_, a.owed.sit rfl e₁ (seats_sit ..) (fun j id' u => seats_sit_ne _ _ u) rfl rfl
    (by show 1 ≤ 5; decide) (by show 5 ≠ 7; decide)⟩
  have fresh : ((2, id, i), cm) ∉ w.2.2.2.listed := fun u => good (.inr (by rw [show b₅.listed = _ from m₅.2.2.2]; exact u))
  have mk := ((B.marks.sit (q := { q with step := 5, view, shift := σ }) fun e => (e none₂).elim).make (x := share) none₂ fresh z.honest
    (by rw [shiftOf, if_pos rfl, chair_sit]; exact ev.symm) (fun u => (u rfl).elim) ⟨_, chair_sit .., fun _ => le_rfl⟩).owners
    (Owner.sit (q := { q with step := 5, view, shift := σ }) fun q' e _ => ⟨by show 2 ≤ 5; decide, by rw [← Option.some.inj (ec.symm.trans e)]⟩)
  have la := (Later.sit (value := w.2.2.2.value) (co := w.2.2.1) (q := { q with step := 5, view, shift := σ }) fun e => (e none₂).elim).trans
    (Later.make (cm := cm) (x := share) none₂)
  refine Core.kin (b := w.2.2.2.fixed (2, id, i) share cm) (reseat B la (fun j id' u => ⟨seats_sit_ne _ _ u, seats_sit_ne _ _ u, chair_sit_ne _ _ u, rfl⟩)
    (seats_sit ..) (seats_sit ..) ?_ B.board B.joins rfl rfl B.coins B.lam B.fit (by rw [Bureau.fixed, ← B.lists]; rfl) B.keys B.key B.pair mk rfl rfl rfl
    (fun _ => (B.tossed' (p := p) la mk e₁ (fun _ => rfl) two :)) fun _ => (B.checked' (p := p) la mk e₁ (fun _ => rfl) four.ge :))
    ⟨by rw [Bureau.fixed, Bureau.fixed, show b₅.toLists = _ from m₅.1], m₅.2.1, by rw [Bureau.fixed, Bureau.fixed, show b₅.value = _ from m₅.2.2.1], m₅.2.2.2⟩
  have flat (u : p.set ∩ C = ∅) : σ = 0 := eσ ▸ sum_eq_zero fun l _ => by simp [slant, u]
  exact { z with
    step := rfl, commit := rfl
    free := fun v => absurd v (by show ¬ 5 < 3; decide)
    empty := fun v => absurd v (by show ¬ 5 = 0; decide)
    chair := fun _ => ⟨_, chair_sit .., { f with step := rfl, share := fun _ => rfl, plain := flat }⟩
    first := fun _ => ⟨(la.made _ _ (z.first one).1).1, (la.made _ _ (z.first one).2).1⟩
    fifth := fun _ => ⟨update_self .., update_self ..⟩
    lines := fun _ l hl kind ne => ⟨la.held mk (z.lines two l hl kind ne).1, (z.lines two l hl kind ne).2⟩
    seeded := fun _ => z.seeded (by omega)
    commits := fun v => absurd v (by show ¬ 5 = 6; decide) }
end Glaze.Game.Quantum.Pool
