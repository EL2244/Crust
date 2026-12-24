import Glaze.Game.Quantum.Proof.Pool.TiedSeeds
/-! # The seeds of all complete lists of a pool -/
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
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
  {i : Party Γ.ρ} {run : ℕ} {id : B32} {d : τ}
variable {c : Clerk Γ} {b : Bureau Γ} {T : Tab (Ora₂.Ans (Γ := Γ))} {u u' : Up Γ} {co co' : CoinSt Γ}
  {lo : Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)} {own : Party Γ.ρ → Label Γ → Dig → Prop} {p p' : Seat Γ}
theorem secret_of {s : Lists Γ} {kind S cms x} (e : s.secrets kind id S cms = some x) {l} (hl : l ∈ S) : s.secret (kind, id, l) (cms l) = some (x l) := by
  unfold Lists.secrets at e
  split_ifs at e with a
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (a l hl)
  rw [← Option.some.inj e]; simp only [hy, Option.getD_some]
theorem of_onSet {S : Finset (Party Γ.ρ)} {f : Party Γ.ρ → α} {l y} (e : onSet S f l = some y) : l ∈ S ∧ y = f l := by
  unfold onSet at e
  split_ifs at e with a
  exact ⟨a, (Option.some.inj e).symm⟩
theorem tossIn_onSet (c : Clerk Γ) (S : Finset (Party Γ.ρ)) (f : Party Γ.ρ → Dig × Dig × B32) :
    tossIn c id (onSet S f) = onSet S fun l => ((f l).1, c.standing (0, id, l) (f l).2.1 (f l).2.2) := by
  funext l; unfold tossIn onSet; split_ifs <;> rfl
theorem checkIn_onSet (c : Clerk Γ) (S : Finset (Party Γ.ρ)) (f : Party Γ.ρ → Dig × B32) :
    checkIn c id (onSet S f) = onSet S fun l => c.standing (1, id, l) (f l).1 (f l).2 := by
  funext l; unfold checkIn onSet; split_ifs <;> rfl
theorem Sits.sized {value} (z : Sits g C K c value co i id p p') : sizeOf' co id = some p.size := by
  obtain ⟨q, e, -, s, -⟩ := z.coins
  rw [sizeOf', e, Option.map_some, s]
/-- Seat and chair from a given step on. -/
theorem Base.filtered {s t} (B : Base g C K k own s c t) (i id) {n : ℕ} (one : 1 ≤ n) (seven : n ≤ 7) :
    (s.1.seats i id).filter (fun p : Seat Γ => n ≤ p.step) = none ∧ (c.chair i id).filter (fun p : Chair Γ => n ≤ p.step) = none ∧
      (∀ p, s.1.seats i id = some p → ¬ n ≤ p.step) ∨ ∃ p p' q, s.1.seats i id = some p ∧ n ≤ p.step ∧ Sits g C K c s.2.2.value s.2.1 i id p p' ∧ Faces C q p p' ∧
      (s.1.seats i id).filter (fun p : Seat Γ => n ≤ p.step) = some p ∧ (c.chair i id).filter (fun p : Chair Γ => n ≤ p.step) = some q := by
  rcases B.seats i id with ⟨x, -, y, -⟩ | ⟨p, p', x, -, z⟩
  · exact .inl ⟨by simp [x], by simp [y], by simp [x]⟩
  by_cases e : n ≤ p.step
  · obtain ⟨q, y, f⟩ := z.chair (by omega)
    exact .inr ⟨p, p', q, x, e, z, f, by simp [x, e], by simp [y, f.step, e, seven]⟩
  · refine .inl ⟨by simpa [x] using e, ?_, by simpa [x] using e⟩
    by_cases a : p.step = 0
    · simp [z.empty a]
    · obtain ⟨q, y, f⟩ := z.chair (by omega)
      simp [y, f.step]; omega
variable (g C K k) in
/-- The states of both loops: only written points, seeds and the table have changed. -/
def Along (c : Clerk Γ) (u : Up Γ) (co : CoinSt Γ) (u' : Up Γ) (co' : CoinSt Γ) (lo : Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)) (d : τ)
    (r : Bureau Γ × τ × Unit) (r' : Clerk Γ × τ × Hall Γ × Unit) : Prop :=
  r.2 = (d, ()) ∧ ∃ T', r'.2 = (d, (lo, u', co', T'), ()) ∧ Base g C K k (Owner c) (u, co, r.1) r'.1 (u', co', T') ∧ More c r'.1
theorem tosses_tied (N : Γ.ρ.N ≤ 256) (B : Base g C K k (Owner c) (u, co, b) c (u', co', T)) :
    Until (·.1.bad) (fun r r' => Along g C K k c u co u' co' lo d r r' ∧ ∀ i p, u.seats i id = some p → Tossed g k r'.1 id p)
      (lawWith (deskL g D) ((kit₂ C).raise (b.tosses 6 u (g.tr k) id)) (d, ())) (lawWith (deskR g C K k D Qa Qs Qr) (c.tosses id) (d, (lo, u', co', T), ())) := by
  rw [law_raise, Clerk.tosses, (gives_hash _).then_eq, B.key, Bureau.tosses]
  simp only [show take 64 (g.hash k.pk.encode) = g.tr k from rfl]
  refine (until_fold (Bad := Bureau.bad) (Done := fun j (c : Clerk Γ) => ∀ p, u.seats j id = some p → Tossed g k c id p) (fun a j x => ?_) _ ?_
    (r := (b, d, ())) (r' := (c, d, (lo, u', co', T), ())) ⟨rfl, T, rfl, B, .refl⟩).mono fun _ _ _ x => ⟨x.1, fun j => x.2.1 j (List.mem_finRange j)⟩
  · generalize (Bind.bind _ _ : Option _) = o
    rcases o with _ | ⟨p, y⟩
    exacts [x, leaves_imp (Bureau.even_draw 6 a _ _) fun _ e => e.bad x]
  rintro j - ⟨b₁, _⟩ ⟨c₁, _⟩ ⟨rfl, T₁, rfl, B₁, m₁⟩
  dsimp only at B₁ m₁
  have lists : c₁.toLists = b₁.toLists := B₁.lists
  rcases B₁.filtered j id (n := 2) (by decide) (by decide) with ⟨x, y, z⟩ | ⟨p, p', q, e, two, z, f, x, y⟩ <;> dsimp only at x y ⊢ <;> rw [x, y]
  · exact .pure fun _ => ⟨⟨rfl, _, rfl, B₁, m₁⟩, fun p e a => (z p e a).elim, fun _ x => x⟩
  simp only [Option.bind_eq_bind, Option.bind_some, f.set, f.lines, ← lists]
  rcases s : c₁.secrets 0 id p.set fun l => (p.lines l).2.1 with _ | v
  · exact .pure fun _ => ⟨⟨rfl, _, rfl, B₁, m₁⟩, fun p₂ e₂ _ v hv => (by cases e.symm.trans e₂; cases s.symm.trans hv), fun _ x => x⟩
  simp only [Option.bind_some, Option.pure_def, Option.elim_some, f.set, f.lines, f.size]
  have done {c₂ : Clerk Γ} (m : More c₁ c₂) (w : c₂.written (.toss (g.tr k) id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, v l))) ≠ none) :
      (∀ p, u.seats j id = some p → Tossed g k c₂ id p) ∧ ∀ j, (∀ p, u.seats j id = some p → Tossed g k c₁ id p) → ∀ p, u.seats j id = some p → Tossed g k c₂ id p :=
    ⟨fun p₂ e₂ _ v' hv => by
      cases e.symm.trans e₂
      obtain ⟨_, _, rfl, -⟩ := m
      cases s.symm.trans hv; exact w, fun _ h p e => (h p e).more m⟩
  by_cases w : c₁.written (.toss (g.tr k) id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, v l))) = none
  · have kn (l y) (h : onSet p.set (fun l => ((p.lines l).1, (p.lines l).2.1, v l)) l = some y) : Known c₁ (0, id, l) y.2.1 y.2.2 := by
      obtain ⟨hl, rfl⟩ := of_onSet h
      exact ⟨secret_of s hl, (z.lines two l hl 0 (by decide)).1⟩
    have fr := B₁.pages.freshToss B₁.marks N kn w
    refine (draw_expose lists B₁.pages.under rfl rfl rfl (PMF.map_id _).symm (fun s y hy => ?_) w (by rwa [tossIn_onSet] at fr)).mono ?_
    · simp only [List.mem_cons, List.mem_flatMap, List.mem_map] at hy
      rcases hy with rfl | ⟨_, -, _, -, rfl⟩ <;> simp [seedOf]
    rintro r r' - ⟨x₁, x₂, x₃, T', x₄, dr⟩
    have P := B₁.pages.drewToss (by rw [tossIn_onSet]; exact dr) kn fr z.sized fun s => ⟨.head _, fun l hl n hn => .tail _ (List.mem_flatMap.2
      ⟨l, mem_toList.2 (by_contra fun a => hl (if_neg a)), List.mem_map_of_mem (List.mem_range.2 hn)⟩)⟩
    obtain ⟨sd, a, -⟩ := dr.seed
    exact ⟨⟨x₁, T', x₄, B₁.more dr.more x₂ x₃ P, m₁.trans dr.more⟩, done dr.more (by simp [show r'.1.written _ = _ from a])⟩
  · rw [Bureau.draw, if_neg fun a => w (lists ▸ a.2), Clerk.expose, if_neg w]
    exact .pure fun _ => ⟨⟨rfl, _, rfl, B₁, m₁⟩, done .refl w⟩
theorem checks_tied (N : Γ.ρ.N ≤ 256) (B : Base g C K k (Owner c) (u, co, b) c (u', co', T)) :
    Until (·.1.bad) (fun r r' => Along g C K k c u co u' co' lo d r r' ∧ ∀ i p, u.seats i id = some p → Checked r'.1 id p)
      (lawWith (deskL g D) ((kit₂ C).raise (b.checks 6 u id)) (d, ())) (lawWith (deskR g C K k D Qa Qs Qr) (c.checks id) (d, (lo, u', co', T), ())) := by
  rw [law_raise, Clerk.checks, Bureau.checks]
  refine (until_fold (Bad := Bureau.bad) (Done := fun j (c : Clerk Γ) => ∀ p, u.seats j id = some p → Checked c id p) (fun a j x => ?_) _ ?_
    (r := (b, d, ())) (r' := (c, d, (lo, u', co', T), ())) ⟨rfl, T, rfl, B, .refl⟩).mono fun _ _ _ x => ⟨x.1, fun j => x.2.1 j (List.mem_finRange j)⟩
  · generalize (Bind.bind _ _ : Option _) = o
    rcases o with _ | ⟨p, y⟩
    exacts [x, Hybrid.leaves_bind' (Bureau.even_draw 6 a _ _) fun _ e => leaves_imp (Bureau.even_fill 6 _ _) fun _ e' => e'.bad (e.bad x)]
  rintro j - ⟨b₁, _⟩ ⟨c₁, _⟩ ⟨rfl, T₁, rfl, B₁, m₁⟩
  dsimp only at B₁ m₁
  have lists : c₁.toLists = b₁.toLists := B₁.lists
  rcases B₁.filtered j id (n := 4) (by decide) (by decide) with ⟨x, y, z⟩ | ⟨p, p', q, e, four, z, f, x, y⟩ <;> dsimp only at x y ⊢ <;> rw [x, y]
  · exact .pure fun _ => ⟨⟨rfl, _, rfl, B₁, m₁⟩, fun p e a => (z p e a).elim, fun _ x => x⟩
  simp only [Option.bind_eq_bind, Option.bind_some, f.set, f.lines, ← lists]
  rcases s : c₁.secrets 1 id p.set fun l => (p.lines l).2.2 with _ | v
  · exact .pure fun _ => ⟨⟨rfl, _, rfl, B₁, m₁⟩, fun p₂ e₂ _ v hv => (by cases e.symm.trans e₂; cases s.symm.trans hv), fun _ x => x⟩
  simp only [Option.bind_some, Option.pure_def, Option.elim_some, f.set, f.lines, f.size, f.seed, f.links]
  rw [lawWith_seq, lawWith_seq]
  refine Until.bind (Bad := (·.1.bad)) (Post := fun r r' => Along g C K k c u co u' co' lo d r r' ∧ More c₁ r'.1 ∧
    r'.1.written (.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, v l))) ≠ none) ?_
    (fun a x => lawWith_leaves (leaves_imp (Bureau.even_fill 6 _ _) fun _ e => e.bad x) _) ?_
  · by_cases w : c₁.written (.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, v l))) = none
    · have kn (l y) (h : onSet p.set (fun l => ((p.lines l).2.2, v l)) l = some y) : Known c₁ (1, id, l) y.1 y.2 := by
        obtain ⟨hl, rfl⟩ := of_onSet h
        exact ⟨secret_of s hl, (z.lines (by omega) l hl 1 (by decide)).1⟩
      have fr := B₁.pages.freshCheck B₁.marks N kn w
      refine (draw_expose lists B₁.pages.under rfl rfl rfl (PMF.map_id _).symm (fun s y hy => ?_) w (by rwa [checkIn_onSet] at fr)).mono ?_
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; simp [seedOf]
      rintro r r' - ⟨x₁, x₂, x₃, T', x₄, dr⟩
      have P := B₁.pages.drewCheck (by rw [checkIn_onSet]; exact dr) kn fr z.sized fun s n hn => List.mem_map_of_mem (List.mem_range.2 hn)
      obtain ⟨sd, a, -⟩ := dr.seed
      exact ⟨⟨x₁, T', x₄, B₁.more dr.more x₂ x₃ P, m₁.trans dr.more⟩, dr.more, by simp [show r'.1.written _ = _ from a]⟩
    · rw [Bureau.draw, if_neg fun a => w (lists ▸ a.2), Clerk.expose, if_neg w]
      exact .pure fun _ => ⟨⟨rfl, _, rfl, B₁, m₁⟩, .refl, w⟩
  rintro ⟨b₂, _⟩ ⟨c₂, _⟩ - ⟨⟨rfl, T₂, rfl, B₂, m₂⟩, m, w⟩
  obtain ⟨sd, w⟩ := Option.ne_none_iff_exists'.1 w
  have lists : c₂.toLists = b₂.toLists := B₂.lists
  dsimp only at w m B₂ m₂ ⊢
  rw [← lists, w, Option.getD_some, show (c₂.written (.checkSeed id q.seed (onSet q.set fun l => ((q.lines l).2.2, v l)))).getD 0 = sd by
    rw [f.seed, f.set, f.lines, w]; rfl]
  refine (fill_copy (zs := [.view p.seed sd ((List.range p.size).map p.links)]) lists B₂.pages.under (by simp [seedOf])).mono ?_
  rintro r r' - ⟨⟨x₁, x₂, x₃, T', x₄, fl⟩, x₅⟩
  refine ⟨⟨x₁, T', x₄, B₂.more fl.more x₂ x₃ (B₂.pages.filled fl), m₂.trans fl.more⟩, fun p₂ e₂ _ v' hv => ?_, fun _ h p e => (h p e).more (m.trans fl.more)⟩
  cases e.symm.trans e₂
  obtain rfl : v = v' := by
    obtain ⟨_, _, a, -⟩ := m.trans fl.more
    rw [a] at hv; exact Option.some.inj (s.symm.trans hv)
  exact ⟨sd, fl.more.grows _ _ w, x₅ _ (.head _)⟩
end Glaze.Game.Quantum.Pool
