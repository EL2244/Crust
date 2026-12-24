import Ml87.Glaze.SmallPool.Proof.Session.HonestSeats
import Ml87.Glaze.SmallPool.Proof.HonestValues
import Ml87.Glaze.SmallPool.Proof.Session.Sitting
-- At the constants of ML-DSA-87.
/-! # The session can be played

The steps of the same file of the joined form that read the layout, for both families. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Function Classical
open Finset hiding image
variable {Γ : Setting} {φ : ℕ} {T : Finset (Party Γ.ρ)} {B : Order Γ}

open Moulin.Engine (Sent Got lawD Echo)
theorem relay_calm [Cap] {m : Party Γ.ρ → Sent (setup Γ ∅)} (h : ∀ j ∈ T, Calm (m j)) {j} (hj : j ∈ T) : MoulinUnaided.Engine.Witness.relay (task φ T B) (layout (task φ T B)) 0 m j = hub φ T B m j := by
  unfold MoulinUnaided.Engine.Witness.relay hub
  rw [show ∑ i ∈ (task (C := ∅) φ T B).old, (m i).dealing (some j) = 0 from sum_eq_zero fun i hi => congrFun (h i hi).1 _, ite_self]
  congr 1
  rcases (m j).echo with _ | e
  · rfl
  rcases q : (task (C := ∅) φ T B).old.sort (· ≤ ·) with _ | ⟨i, l⟩
  · rfl
  have hi : i ∈ T := (mem_sort (· ≤ ·)).1 (show i ∈ (task (C := ∅) φ T B).old.sort (· ≤ ·) by rw [q]; exact .head _)
  rcases c : (m i).coin with _ | c'
  exacts [by simp [c], by simp [c, (h i hi).2.1 c' c]]
theorem plays : Plays := fun Γ φ r id T B onl hr hT row blocks file sv bad _ l nd all x hx => by
  obtain ⟨hG, two⟩ := setup_fine onl.1
  have ord : order (task (C := ∅) φ T B) = B := order_task' row blocks file
  have ne : T.Nonempty := card_pos.1 (by omega)
  have ok : (task (C := ∅) φ T B).Ok := ⟨nofun, fun _ _ => mem_filter.2 ⟨mem_univ _, rfl⟩, hT, le_rfl, by norm_num, dvd_rfl⟩
  have hρ : (rules (Γ := Γ) (C := ∅) r).Ok := fits Γ ∅
  obtain ⟨pl, z, hz⟩ := served_plays onl sv ord ne hx
  generalize eR : (pool (task (C := ∅) φ T B)).R = R at pl
  obtain ⟨s, hs, -, ms, κ, out, y, len, calm, hy, ho, sums, tr⟩ := relayed_paths (L := layout (task φ T B)) hG ok rfl (hρ _ ok) (n := R + 3) pl (z := z) fun D y a b c => (hz D y a b c).1
  have values := (hz _ y rfl rfl hy).2 out ho (fun j => (κ j).σ) fun v hv => sums v hv.1 hv.2
  obtain ⟨pre, m₀, m₁, m₂, post, rfl, lp, lq⟩ := three_parts (l := ms) (n := 3 + R) (by omega)
  have tails : ∀ j, ∃ x₀ k₀, j ∈ T → x₀ ∈ (lawD false (Moulin.Engine.drawn j)).support ∧ (∀ m ∈ post.head?, (m j).body = {}) ∧
      Trace ((Moulin.Engine.scene (rules r) s (task φ T B)).party j x₀).run (pre.map fun m => (m j, hub φ T B m j)) (.inr (m₀ j, k₀)) ∧ ∀ r₀ r₁ r₂ : Got _, 4 * B.quartets ≤ r₂.body.vals.length →
        ∃ n₁ k₁ n₂ k₂ κ', k₀ r₀ = .ask (.send n₁) k₁ ∧ k₁ r₁ = .ask (.send n₂) k₂ ∧ (Calm n₁ ∧ n₁.echo = none) ∧ (Calm n₂ ∧ n₂.echo = none) ∧
          Trace (k₂ r₂) (post.map fun m => (m j, hub φ T B m j)) (.inl (some κ')) ∧ κ'.σ = (κ j).σ ∧ κ'.out.map (·.held) = (κ j).out.map (·.held) := fun j => by
    by_cases hj : j ∈ T
    swap; · exact ⟨(lawD false (Moulin.Engine.drawn j)).support_nonempty.some, fun _ => .ret none, fun h => absurd h hj⟩
    obtain ⟨-, x₀, hx₀, t⟩ := tr j hj
    rw [List.map_congr_left fun m hm => congrArg (m j, ·) (relay_calm (φ := φ) (T := T) (B := B) (fun i hi => ((calm m hm).choose_spec i hi).1) hj), List.map_append] at t
    obtain ⟨body, k₀, t₀, free⟩ := tail_free (D := Moulin.Engine.scene (rules r) s (task φ T B)) rfl rfl (by rw [List.length_map, lp]; exact congrArg (3 + ·) eR.symm) t
      fun y hy => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; rfl
    exact ⟨x₀, k₀, fun _ => ⟨hx₀, fun m hm => body _ (by rw [List.head?_map, hm]; rfl), t₀, fun r₀ r₁ r₂ h => free r₀ r₁ r₂ (by rwa [show (Moulin.Engine.scene (rules r) s (task φ T B)).t = task φ T B from rfl, ord])⟩⟩
  choose x₀ k₀ tails using tails
  have firsts : ∀ j, ∃ y, j ∈ T → Hop₁ ((Moulin.Engine.scene (rules r) s (task φ T B)).party j (x₀ j)).run y ∧ Trace (resume y) (pre.map fun m => (m j, hub φ T B m j)) (.inr (m₀ j, k₀ j)) := fun j => by
    by_cases hj : j ∈ T
    · exact (tails j hj).2.2.1.resume.imp fun _ h _ => h
    · exact ⟨.inl none, fun h => absurd h hj⟩
  choose st₀ firsts using firsts
  have sub {m} (hm : m ∈ pre ∨ m = m₀ ∨ m ∈ post) : ∃ e, ∀ j ∈ T, Calm (m j) ∧ (m j).echo = e := calm m <| by
    obtain h | rfl | h := hm
    exacts [List.mem_append_left _ h, List.mem_append_right _ (.head _), List.mem_append_right _ (.tail _ (.tail _ (.tail _ h)))]
  have living {y fin} {p : List (Party Γ.ρ → Sent (setup Γ ∅))} {j} (hj : j ∈ T) (t : Trace (resume y) (p.map fun m => (m j, hub φ T B m j)) fin) (n : p ≠ [])
      (c : ∀ m ∈ p, ∃ e, ∀ j ∈ T, Calm (m j) ∧ (m j).echo = e) : Alive y ∧ ∀ m ∈ p.head?, bodyOf y = (m j).body := by
    obtain ⟨m, p, rfl⟩ := List.exists_cons_of_ne_nil n
    obtain ⟨_, rfl, -⟩ := resume_cons t
    exact ⟨⟨nofun, fun _ e => by cases e; exact ((c m (.head _)).choose_spec j hj).1⟩, fun _ e => by cases e; rfl⟩
  have npre : pre ≠ [] := by rintro rfl; simp at lp; omega
  have npost : post ≠ [] := by rintro rfl; cases lq
  obtain ⟨y₀, w₀, c₀, lk₀, b₀, f₀⟩ := start_path (bad := bad) (d := {}) (sp := fun _ => none) (o := []) ok ((card_le_univ _).trans (by simpa using hr))
    (fun j hj => ⟨_, (tails j hj).1, (firsts j hj).1, (living hj (firsts j hj).2 npre fun m hm => sub (.inl hm)).1⟩) _ [] ⟨[], [], [], []⟩ (fun _ => none) rfl ⟨nofun, rfl⟩ rfl nofun
  obtain ⟨e₀, ce₀⟩ := sub (.inr (.inl rfl))
  obtain ⟨y₁, d₁, w₁, cs, c₁, lk₁, lc, k₁, f₁, rd⟩ := relay_path (r := r) (s := s) (bad := bad) (sp := fun _ => none) (o := []) (fin := fun j => .inr (m₀ j, k₀ j))
    (fun j hj => ⟨nofun, fun _ e => by cases e; exact (ce₀ j hj).1⟩) pre (List.range (3 + R)) [] st₀ w₀ y₀ {} (by rw [List.length_range, lp]) lk₀ (fun j hj => (firsts j hj).2)
    (fun m hm => sub (.inl hm)) b₀ (.inr (by simp only [past, eR, lp, List.length_nil]; omega))
  rw [List.append_nil] at lk₁
  have p₀ : past (task (C := ∅) φ T B, cs) = 0 := by simp only [past, eR, lc, lp]; omega
  obtain ⟨d₂, c₂, tk, seat⟩ := seat_path (r := r) (s := s) (bad := bad) (sp := fun _ => none) (o := []) (id := id) sv lk₁ _ d₁ (sort_nodup T (· ≤ ·))
    (fun j hj => ⟨(mem_sort _).1 hj, rd npre (by simp only [past, eR, lp, List.length_nil]; omega) j ((mem_sort _).1 hj), by rw [k₁.2.1]⟩) (by rw [k₁.1]; nofun)
  have tk := tk (.inl (List.ne_nil_of_mem ((mem_sort _).2 ne.choose_spec)))
  have seat (j) (hj : j ∈ T) := seat j (.inl ((mem_sort _).2 hj))
  obtain ⟨sp₁, t₁, q₁⟩ := take_turns (r := r) (s := s) (bad := bad) (o := []) ord lk₁ tk l (fun _ => none) nd fun j hj => ⟨(all j).1 hj, seat j ((all j).1 hj), rfl⟩
  have o₁ : Orderly (rules r) s w₁ := Flow.orderly hρ (f₀.trans f₁) orderly_empty
  have ncs : cs ≠ [] := by rintro rfl; rw [lp] at lc; simp at lc; omega
  intro net every
  have rest (lines secrets lam ties) (links : List Four) (hl : links.length = B.quartets) : (∃ z₃ z₄ z₅ z₆, every (Run.seal id lines) (fun _ => ()) (s, d₂, sp₁, w₁, []) z₃ ∧
      every (Run.open id secrets lam) (fun _ => ()) z₃ z₄ ∧ every (.vouch id ⟨lines, secrets, lam, links, ties⟩) (fun _ => ()) z₄ z₅ ∧ net ((driver Γ ∅ φ r).after id T B) z₅ z₆ ∧
      ∀ i ∈ T, (some (taken T w₁ i), z₆) ∈ ((engine Γ ∅ r).own bad i (.passed id) z₆).support) ∧ ∀ j ∈ T, taken T w₁ j = quartetAt (out.held.map (portion (task (C := ∅) φ T B) j (κ j).σ)) := by
    let v : Transcript Γ := ⟨lines, secrets, lam, links, ties⟩
    let got (x : Run Γ) : Got (setup Γ ∅) := ⟨{ vals := said x }, 0, 0, (0, 0, 1, 0), 0, none⟩
    have long : 4 * B.quartets ≤ (got (.vouch id v)).body.vals.length := by
      show 4 * B.quartets ≤ (_ ++ _ : List _).length
      rw [List.length_append, (flat_links _).1, hl]; omega
    have : ∀ j, ∃ n₁ k₁ n₂ k₂ κ' st₃, j ∈ T → k₀ j (got (Run.seal id lines)) = .ask (.send n₁) k₁ ∧ k₁ (got (Run.open id secrets lam)) = .ask (.send n₂) k₂ ∧ (Calm n₁ ∧ n₁.echo = none) ∧ (Calm n₂ ∧ n₂.echo = none) ∧
        Hop₁ (k₂ (got (.vouch id v))) st₃ ∧ Trace (resume st₃) (post.map fun m => (m j, hub φ T B m j)) (.inl (some κ')) ∧ κ'.σ = (κ j).σ ∧ κ'.out.map (·.held) = (κ j).out.map (·.held) := fun j => by
      by_cases hj : j ∈ T
      swap; · exact ⟨{}, fun _ => .ret none, {}, fun _ => .ret none, κ j, .inl none, fun h => absurd h hj⟩
      obtain ⟨n₁, k₁, n₂, k₂, κ', a, b, c, d, t, e⟩ := (tails j hj).2.2.2 _ _ _ long
      obtain ⟨st₃, h, t⟩ := t.resume
      exact ⟨n₁, k₁, n₂, k₂, κ', st₃, fun _ => ⟨a, b, c, d, h, t, e⟩⟩
    choose n₁ k₁ n₂ k₂ κ' st₃ hs using this
    have live (j) (hj : j ∈ T) := living hj (hs j hj).2.2.2.2.2.1 npost fun m hm => sub (.inr (.inr hm))
    obtain ⟨sp₂, w₂, t₂, q₂, lk₂, f₂⟩ := say_round (r := r) (s := s) (bad := bad) (o := []) (x := Run.seal id lines) (a := ()) (pre := []) (st' := fun j => .inr (n₁ j, k₁ j)) (by intro i sp w c a b; simp [a, b])
      lk₁ ncs (fun j hj => ⟨_, _, rfl, (ce₀ j hj).1, (ce₀ j hj).2, (hs j hj).1 ▸ .fly .., nofun, fun _ e => by cases e; exact (hs j hj).2.2.1.1⟩) nd all seat fun j hj => (q₁ j).trans (if_pos ((all j).2 hj))
    obtain ⟨sp₃, w₃, t₃, q₃, lk₃, f₃⟩ := say_round (r := r) (s := s) (bad := bad) (o := []) (x := Run.open id secrets lam) (a := ()) (st' := fun j => .inr (n₂ j, k₂ j)) (by intro i sp w c a b; simp [a, b])
      lk₂ nofun (fun j hj => ⟨_, _, rfl, (hs j hj).2.2.1.1, (hs j hj).2.2.1.2, (hs j hj).2.1 ▸ .fly .., nofun, fun _ e => by cases e; exact (hs j hj).2.2.2.1.1⟩) nd all seat q₂
    obtain ⟨sp₄, w₄, t₄, q₄, lk₄, f₄⟩ := say_round (r := r) (s := s) (bad := bad) (o := []) (x := .vouch id v) (a := ()) (st' := st₃) (by intro i sp w c a b; simp [a, b])
      lk₃ nofun (fun j hj => ⟨_, _, rfl, (hs j hj).2.2.2.1.1, (hs j hj).2.2.2.1.2, (hs j hj).2.2.2.2.1, (live j hj).1⟩) nd all seat q₃
    obtain ⟨y₅, d₅, w₅, cs', c₅, lk₅, -, -, f₅, -⟩ := relay_path (r := r) (s := s) (bad := bad) (sp := sp₄) (o := []) (fin := fun j => .inl (some (κ' j))) (fun j hj => ⟨nofun, nofun⟩) post (List.range 4) _ st₃ w₄
      (fun _ => some ({}, 0)) d₂ (by rw [List.length_range, lq]) lk₄ (fun j hj => (hs j hj).2.2.2.2.2.1) (fun m hm => sub (.inr (.inr hm))) (fun j hj => by
        obtain ⟨m, p, rfl⟩ := List.exists_cons_of_ne_nil npost
        rw [(live j hj).2 m rfl, (tails j hj).2.1 m rfl]; rfl) (.inl (by simp only [past, List.length_cons] at p₀ ⊢; omega))
    have flow : Flow (rules r) s w₁ w₅ := ((f₂.trans f₃).trans f₄).trans f₅
    have ends (j) (hj : j ∈ T) : (κ' j).out = some ⟨code (id, v), outputs (task φ T B, cs)⟩ ∧ taken T w₁ j = quartetAt ((outputs (task (C := ∅) φ T B, cs)).map (portion (task (C := ∅) φ T B) j (κ' j).σ)) := by
      obtain ⟨a, ha, pa⟩ := lk₁.seat j hj
      obtain ⟨b, hb, pb⟩ := lk₅.seat j hj
      obtain yg | ⟨σ, sa⟩ := o₁.stage a (List.mem_of_getElem? ha)
      · have := yg.short; rw [pa.dg, lc, lp] at this; omega
      have h₀ := p₀.ge
      have h₁ : 0 ≤ past (task (C := ∅) φ T B, ⟨(got (Run.seal id lines)).body, fun _ => .inr 0, fun _ => [], 0⟩ :: cs) := by rw [past_cons (d := (_, cs))]; omega
      have h₂ := h₁.trans (lt_add_one _).le |>.trans_eq (past_cons (d := (_, _ :: cs)) (x := ⟨(got (Run.open id secrets lam)).body, fun _ => .inr 0, fun _ => [], 0⟩)).symm
      have h₃ := h₂.trans (lt_add_one _).le |>.trans_eq (past_cons (d := (_, _ :: _ :: cs)) (x := ⟨(got (.vouch id v)).body, fun _ => .inr 0, fun _ => [], 0⟩)).symm
      obtain ⟨g₁, g₂, g₃, -⟩ := grown h₀ (d' := b.dg) (by rw [pb.dg]) (by rw [pb.dg]; exact ((List.suffix_append [_, _, _] cs).trans (List.suffix_append ..)))
      obtain ⟨-, -, -, g₄⟩ := grown h₃ (d' := b.dg) (by rw [pb.dg]) (by rw [pb.dg]; exact List.suffix_append ..)
      rw [later_cons (d := (_, _ :: _ :: cs)) h₂, later_cons (d := (_, _ :: cs)) h₁, later_cons (d := (_, cs)) h₀,
        List.eq_nil_of_length_eq_zero (l := later (_, cs)) (by have := length_later h₀; omega)] at g₄
      obtain ⟨e, v₀, v₁, v₂, _, _, lt, o, -⟩ := (flow.stands hρ o₁ ha sa b hb).1.ended' pb.kept (h₀.trans g₁)
      rw [lt] at g₄
      simp only [List.nil_append, List.cons_append, List.cons_prefix_cons] at g₄
      have same : outputs b.dg = outputs (task (C := ∅) φ T B, cs) := by unfold outputs wanted; rw [g₂, g₃, pb.dg]
      refine ⟨?_, ?_⟩
      · rw [o, same, ← g₄.2.2.1, show 4 * (order b.dg.1).quartets = 4 * links.length by rw [pb.dg, ord, hl]]
        exact congrArg (fun y => some (⟨y, _⟩ : Moulin.Engine.Results)) (List.drop_left' (flat_links links).1)
      · rw [taken, ha, Option.elim_some, sa.shares' (by rw [pa.wait]; nofun) (pa.dg ▸ p₀), holding, pa.dg, pa.party, e]
    obtain ⟨e, w₆, c₆, told, sh⟩ := pass_path (bad := bad) (d := d₅) (sp := sp₄) (o := []) ne (flow.orderly hρ o₁) lk₅ (by simp) fun j hj => (ends j hj).1
    refine ⟨⟨_, _, _, _, t₂, t₃, t₄, Can.bind c₅ c₆, fun i hi => ?_⟩, fun j hj => ?_⟩
    · simp only [notMem_empty, if_false, q₄ i hi, Option.bind_eq_bind, Option.bind_some, List.nil_append, List.cons_append, List.find?_cons, told]
      rw [decide_eq_true ⟨v, rfl, rfl⟩, (ends i hi).2, ← sh i hi]
      exact (PMF.mem_support_pure_iff ..).2 rfl
    · have := (hs j hj).2.2.2.2.2.2.2
      rw [(ends j hj).1, (tr j hj).1] at this
      rw [(ends j hj).2, (hs j hj).2.2.2.2.2.2.1, show outputs _ = out.held from Option.some.inj this]
  refine ⟨(s, {}, fun _ => none, ⟨[], [], [], []⟩, []), (PMF.mem_support_map_iff ..).2 ⟨s, fixed_draws Moulin.Engine.crs ▸ hs, rfl⟩, _, _, taken T w₁, Can.bind c₀ (Can.bind (by rw [eR]; exact c₁) c₂), t₁,
    fun g => ?_, fun lines secrets lam ties => (rest lines secrets lam ties _ (by simp)).1⟩
  rw [← values g]
  exact sum_congr rfl fun j hj => congrFun ((rest (fun _ => none) (fun _ => none) 0 (fun _ => none) (List.replicate _ 0) List.length_replicate).2 j hj) g

end Glaze.Game.Joined.OnEngine.Squares
