import Ml87.Glaze.Groups.Proof.Engine.HonestPaths
import Ml87.Glaze.Groups.Proof.Engine.HonestSeats
import Ml87.Glaze.Groups.Proof.Engine.HonestValues
import Ml87.Glaze.Groups.Proof.Engine.Sitting
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.HonestMain` for keys on small groups.
/-! # Both sessions can be played -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Function Classical
open Finset hiding image
variable {Γ : Setting} {T : Finset (Party Γ.ρ)} {B : Order Γ}

theorem inTurn_keep {ι σ : Type} {step : ι → σ → σ → Prop} {P : List ι → σ → Prop} (h : ∀ i l z, P (i :: l) z → ∃ y, step i z y ∧ P l y) : ∀ l z, P l z → ∃ z', InTurn step l z z' ∧ P [] z'
  | [], z, p => ⟨z, rfl, p⟩
  | i :: l, z, p => let ⟨y, a, b⟩ := h i l z p; let ⟨z', c, d⟩ := inTurn_keep h l y b; ⟨z', ⟨y, a, c⟩, d⟩
theorem earlyPlays : EarlyPlays := fun Γ id T B ne hT hB bad good l nd all x hx => by
  obtain ⟨h, hh⟩ : ∃ h, (T.sort (· ≤ ·)).head? = some h := Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort _).2 ne.choose_spec)))
  have hm : h ∈ T := (mem_sort _).1 (List.mem_of_mem_head? hh)
  let p : Coins Γ := { set := T, order := B, last := h, named := 0 }
  have deal : padWith 0 x ∈ p.deal.support := (PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩
  intro net every
  obtain ⟨z₂, t₂, A, v, e₂, -, -, full⟩ := inTurn_keep (step := fun i z z' => (some (p.share (padWith 0 x) i), z') ∈ ((early Γ).own bad i (.take id T B) z).support)
    (P := fun l' z => ∃ A v, z id = some { p with taken := A, values := v } ∧ l'.Nodup ∧ (∀ i ∈ l', i ∈ T ∧ i ∉ A) ∧ (v = some (padWith 0 x) ∨ v = none ∧ l' = l)) (fun i l' z ⟨A, v, e, n, m, u⟩ => by
      refine ⟨update z id (some { p with taken := insert i A, values := some (padWith 0 x) }), ?_, _, _, update_self .., (List.nodup_cons.1 n).2, fun j hj => ⟨(m j (.tail _ hj)).1, ?_⟩, .inl rfl⟩
      · simp only [e, Option.elim_some, p, m i (.head _), not_false_eq_true, and_self, if_true]
        refine (PMF.mem_support_map_iff ..).2 ⟨_, ?_, rfl⟩
        obtain rfl | ⟨rfl, -⟩ := u
        exacts [(PMF.mem_support_pure_iff ..).2 rfl, deal]
      · exact fun q => (mem_insert.1 q).elim (fun e => (List.nodup_cons.1 n).1 (e ▸ hj)) (m j (.tail _ hj)).2) l (update (fun _ => none) id (some p))
    ⟨∅, none, update_self .., nd, fun i hi => ⟨(all i).1 hi, notMem_empty _⟩, .inr ⟨rfl, rfl⟩⟩
  obtain rfl : v = some (padWith 0 x) := full.resolve_right fun q => by have := (all h).2 hm; rw [← q.2] at this; cases this
  refine ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, update (fun _ => none) id (some p), z₂, p.share (padWith 0 x), ?_, t₂, fun g => ?_, fun lines secrets lam ties => ?_⟩
  · simp only [net, earlyDriver, hh, Option.elim_some, lawWith_call, true_and, if_pos (show Makes bad T B h from ⟨hT, hB, hm, good h⟩)]
    exact (PMF.mem_support_pure_iff ..).2 rfl
  · simp [Coins.share, p, hm]
  intro links
  have still {y : Run Γ} {a} (e : ∀ i, (early Γ).own bad i y z₂ = pure (a i, z₂)) : every y a z₂ z₂ := by
    obtain ⟨_, t, rfl⟩ := inTurn_keep (step := fun i z z' => (a i, z') ∈ ((early Γ).own bad i y z).support) (P := fun _ z => z = z₂)
      (fun i _ _ q => ⟨z₂, by rw [q, e]; exact (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩) l z₂ rfl
    exact t
  let view : Transcript Γ := ⟨lines, secrets, lam, links, ties⟩
  obtain ⟨z₅, t₅, V, e₅, some', done⟩ := inTurn_keep (step := fun i z z' => ((), z') ∈ ((early Γ).own bad i (.vouch id view) z).support)
    (P := fun l' z => ∃ V, z id = some { p with taken := A, values := some (padWith 0 x), vouched := V } ∧ (∀ i, ∀ u ∈ V i, u = view) ∧ ∀ i ∈ l, i ∈ l' ∨ V i = some view)
    (fun i l' z ⟨V, e, a, b⟩ => by
      have now : (V i).or (some view) = some view := by rcases q : V i with _ | u; exacts [rfl, congrArg some (a i u q)]
      refine ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, update V i (some view), by simp only [update_self, e, Option.map_some, now], fun j u q => ?_, fun j hj => ?_⟩ <;> by_cases n : j = i
      · subst n; exact (Option.some.inj ((update_self j (some view) V).symm.trans q)).symm
      · exact a j u ((update_of_ne n ..).symm.trans q)
      · exact .inr (n ▸ update_self ..)
      · exact (b j hj).imp (fun q => (List.mem_cons.1 q).resolve_left n) fun q => (update_of_ne n ..).trans q) l z₂ ⟨fun _ => none, e₂, nofun, fun _ => .inl⟩
  have vouched (i) (hi : i ∈ T) : V i = some view := (done i ((all i).2 hi)).resolve_left nofun
  refine ⟨z₂, z₂, z₅, z₅, still fun _ => rfl, still fun _ => rfl, t₅, mem_lawWith_pure.2 rfl, fun i hi => (PMF.mem_support_pure_iff ..).2 (Prod.ext ?_ rfl)⟩
  simp only [e₅, vouched i hi, Option.bind_eq_bind, Option.bind_some]
  exact (if_pos ⟨fun j hj _ => vouched j hj, rfl⟩).symm

namespace OnEngine
open Moulin.Engine (Sent Got lawD Echo)
theorem setup_fine [Cap] (hρ : Γ.ρ ∈ keys) : (setup Γ ∅).Ok ∧ 2 ≤ Γ.ρ.T := by
  have h : 2 ≤ Γ.ρ.T ∧ Γ.ρ.T ≤ Γ.ρ.N ∧ Γ.ρ.N ≤ 128 := by
    revert hρ; generalize Γ.ρ = ρ; revert ρ; decide
  refine ⟨⟨fun j => ⟨Nat.le_add_left .., ?_⟩, fun ρ => ⟨fun a _ b _ l => Nat.succ_lt_succ l, h.1, h.2.1.trans h.2.2, by simpa using two_pos.trans_le h.1, ?_⟩⟩, h.1⟩
  · exact (Nat.succ_le_of_lt j.2).trans h.2.2
  · by_cases e : 0 = ρ
    · exact .inr (by simpa [Moulin.Engine.Setup.on, e] using h.2.1)
    · exact .inl (by simp [Moulin.Engine.Setup.on, e])
theorem relay_calm [Cap] {m : Party Γ.ρ → Sent (setup Γ ∅)} (h : ∀ j ∈ T, Calm (m j)) {j} (hj : j ∈ T) : MoulinUnaided.Engine.Witness.relay (task T B) (layout (task T B)) 0 m j = hub T B m j := by
  unfold MoulinUnaided.Engine.Witness.relay hub
  rw [show ∑ i ∈ (task (C := ∅) T B).old, (m i).dealing (some j) = 0 from sum_eq_zero fun i hi => congrFun (h i hi).1 _, ite_self]
  congr 1
  rcases (m j).echo with _ | e
  · rfl
  rcases q : (task (C := ∅) T B).old.sort (· ≤ ·) with _ | ⟨i, l⟩
  · rfl
  have hi : i ∈ T := (mem_sort (· ≤ ·)).1 (show i ∈ (task (C := ∅) T B).old.sort (· ≤ ·) by rw [q]; exact .head _)
  rcases c : (m i).coin with _ | c'
  exacts [by simp [c], by simp [c, (h i hi).2.1 c' c]]
theorem fixed_draws {β : Type} (q : Moulin.Engine.M β) : fixed (fun _ => ()) (Moulin.Engine.draws q : Closed β) = Moulin.Engine.distM 0 q := by
  induction q with
  | ret => rfl
  | coin n k ih => exact congrArg (PMF.bind _) (funext ih)
  | ask x k ih => cases x <;> first | exact ih _ | exact congrArg (PMF.bind _) (funext ih)
theorem three_parts {α : Type} {l : List α} {n : ℕ} (h : l.length = n + 3 + 4) : ∃ pre a b c post, l = pre ++ a :: b :: c :: post ∧ pre.length = n ∧ post.length = 4 := by
  have e := (List.take_append_drop n l).symm
  have q : (l.drop n).length = 7 := by rw [List.length_drop]; omega
  rcases c : l.drop n with _ | ⟨a, _ | ⟨b, _ | ⟨d, post⟩⟩⟩ <;> rw [c] at q e <;> try cases q
  exact ⟨_, a, b, d, post, e, by rw [List.length_take]; omega, by simpa using q⟩
theorem plays : Plays := fun Γ r id T B onl hr hT size row blocks file acc bad _ l nd all x hx => by
  obtain ⟨hG, two⟩ := setup_fine onl.1
  have ord : order (task (C := ∅) T B) = B := order_task row blocks file
  have ne : T.Nonempty := card_pos.1 (by omega)
  have ok : (task (C := ∅) T B).Ok := ⟨nofun, fun _ _ => mem_filter.2 ⟨mem_univ _, rfl⟩, hT, le_rfl, by norm_num, dvd_rfl⟩
  have sv : Served (task (C := ∅) T B) := ⟨by rw [ord]; exact size, by rw [ord]; exact acc⟩
  have hL : layout (task (C := ∅) T B) = (request B).layout True _ := by rw [layout, ord, eq_true sv]
  have hρ : (rules (Γ := Γ) (C := ∅) r).Ok := fits Γ ∅
  have hR : (request B).R ≤ 18 := by
    have : ∀ L ∈ lines, L.chain ≤ 15 := by decide
    have := this _ (onl.2 B.row); have : (request B).w.toNat ≤ 1 := Bool.toNat_le _
    unfold Request.R; rw [show (request B).n = (Γ.line B.row).chain from rfl]; omega
  obtain ⟨z, hz⟩ := pool_values (t := task (C := ∅) T B) acc ne hx
  obtain ⟨s, hs, -, ms, κ, out, y, len, calm, hy, ho, sums, tr⟩ := relayed_paths (L := layout (task T B)) hG ok rfl (hρ _ ok) (n := (request B).R + 3) (hL ▸ plain acc hR rfl) (z := z)
    fun D y a b c => (hz D y a (b.trans hL) c).1
  have values := (hz _ y rfl hL hy).2 out ho (fun j => (κ j).σ) fun v hv => sums v (hL ▸ hv.1) (hL ▸ hv.2)
  obtain ⟨pre, m₀, m₁, m₂, post, rfl, lp, lq⟩ := three_parts (l := ms) (n := 3 + (request B).R) (by omega)
  have tails : ∀ j, ∃ x₀ k₀, j ∈ T → x₀ ∈ (lawD false (Moulin.Engine.drawn j)).support ∧ (∀ m ∈ post.head?, (m j).body = {}) ∧
      Trace ((Moulin.Engine.scene (rules r) s (task T B)).party j x₀).run (pre.map fun m => (m j, hub T B m j)) (.inr (m₀ j, k₀)) ∧ ∀ r₀ r₁ r₂ : Got _, (request B).A ≤ r₂.body.vals.length →
        ∃ n₁ k₁ n₂ k₂ κ', k₀ r₀ = .ask (.send n₁) k₁ ∧ k₁ r₁ = .ask (.send n₂) k₂ ∧ (Calm n₁ ∧ n₁.echo = none) ∧ (Calm n₂ ∧ n₂.echo = none) ∧
          Trace (k₂ r₂) (post.map fun m => (m j, hub T B m j)) (.inl (some κ')) ∧ κ'.σ = (κ j).σ ∧ κ'.out.map (·.held) = (κ j).out.map (·.held) := fun j => by
    by_cases hj : j ∈ T
    swap; · exact ⟨(lawD false (Moulin.Engine.drawn j)).support_nonempty.some, fun _ => .ret none, fun h => absurd h hj⟩
    obtain ⟨-, x₀, hx₀, t⟩ := tr j hj
    rw [List.map_congr_left fun m hm => congrArg (m j, ·) (relay_calm (T := T) (B := B) (fun i hi => ((calm m hm).choose_spec i hi).1) hj), List.map_append] at t
    obtain ⟨body, k₀, t₀, free⟩ := tail_free (D := Moulin.Engine.scene (rules r) s (task T B)) rfl rfl (by rw [List.length_map, lp]; exact congrArg (3 + Request.R <| request ·) ord.symm) t
      fun y hy => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; rfl
    exact ⟨x₀, k₀, fun _ => ⟨hx₀, fun m hm => body _ (by rw [List.head?_map, hm]; rfl), t₀, fun r₀ r₁ r₂ h => free r₀ r₁ r₂ (by rwa [show (Moulin.Engine.scene (rules r) s (task T B)).t = task T B from rfl, ord])⟩⟩
  choose x₀ k₀ tails using tails
  have firsts : ∀ j, ∃ y, j ∈ T → Hop₁ ((Moulin.Engine.scene (rules r) s (task T B)).party j (x₀ j)).run y ∧ Trace (resume y) (pre.map fun m => (m j, hub T B m j)) (.inr (m₀ j, k₀ j)) := fun j => by
    by_cases hj : j ∈ T
    · exact (tails j hj).2.2.1.resume.imp fun _ h _ => h
    · exact ⟨.inl none, fun h => absurd h hj⟩
  choose st₀ firsts using firsts
  have sub {m} (hm : m ∈ pre ∨ m = m₀ ∨ m ∈ post) : ∃ e, ∀ j ∈ T, Calm (m j) ∧ (m j).echo = e := calm m <| by
    obtain h | rfl | h := hm
    exacts [List.mem_append_left _ h, List.mem_append_right _ (.head _), List.mem_append_right _ (.tail _ (.tail _ (.tail _ h)))]
  have living {y fin} {p : List (Party Γ.ρ → Sent (setup Γ ∅))} {j} (hj : j ∈ T) (t : Trace (resume y) (p.map fun m => (m j, hub T B m j)) fin) (n : p ≠ [])
      (c : ∀ m ∈ p, ∃ e, ∀ j ∈ T, Calm (m j) ∧ (m j).echo = e) : Alive y ∧ ∀ m ∈ p.head?, bodyOf y = (m j).body := by
    obtain ⟨m, p, rfl⟩ := List.exists_cons_of_ne_nil n
    obtain ⟨_, rfl, -⟩ := resume_cons t
    exact ⟨⟨nofun, fun _ e => by cases e; exact ((c m (.head _)).choose_spec j hj).1⟩, fun _ e => by cases e; rfl⟩
  have npre : pre ≠ [] := by rintro rfl; simp at lp; omega
  have npost : post ≠ [] := by rintro rfl; cases lq
  have R' : (request (order (task (C := ∅) T B))).R = (request B).R := by rw [ord]
  obtain ⟨y₀, w₀, c₀, lk₀, b₀, f₀⟩ := start_path (bad := bad) (d := {}) (sp := fun _ => none) (o := []) ok ((card_le_univ _).trans (by simpa using hr))
    (fun j hj => ⟨_, (tails j hj).1, (firsts j hj).1, (living hj (firsts j hj).2 npre fun m hm => sub (.inl hm)).1⟩) _ [] ⟨[], [], [], []⟩ (fun _ => none) rfl ⟨nofun, rfl⟩ rfl nofun
  obtain ⟨e₀, ce₀⟩ := sub (.inr (.inl rfl))
  obtain ⟨y₁, d₁, w₁, cs, c₁, lk₁, lc, k₁, f₁, rd⟩ := relay_path (r := r) (s := s) (bad := bad) (sp := fun _ => none) (o := []) (fin := fun j => .inr (m₀ j, k₀ j))
    (fun j hj => ⟨nofun, fun _ e => by cases e; exact (ce₀ j hj).1⟩) pre (List.range (3 + (request B).R)) [] st₀ w₀ y₀ {} (by rw [List.length_range, lp]) lk₀ (fun j hj => (firsts j hj).2)
    (fun m hm => sub (.inl hm)) b₀ (.inr (by simp only [past, R', lp, List.length_nil]; omega))
  rw [List.append_nil] at lk₁
  have p₀ : past (task (C := ∅) T B, cs) = 0 := by simp only [past, R', lc, lp]; omega
  obtain ⟨d₂, c₂, tk, seat⟩ := seat_path (r := r) (s := s) (bad := bad) (sp := fun _ => none) (o := []) (id := id) sv lk₁ _ d₁ (sort_nodup T (· ≤ ·))
    (fun j hj => ⟨(mem_sort _).1 hj, rd npre (by simp only [past, R', lp, List.length_nil]; omega) j ((mem_sort _).1 hj), by rw [k₁.2.1]⟩) (by rw [k₁.1]; nofun)
  have tk := tk (.inl (List.ne_nil_of_mem ((mem_sort _).2 ne.choose_spec)))
  have seat (j) (hj : j ∈ T) := seat j (.inl ((mem_sort _).2 hj))
  obtain ⟨sp₁, t₁, q₁⟩ := take_turns (r := r) (s := s) (bad := bad) (o := []) ord lk₁ tk l (fun _ => none) nd fun j hj => ⟨(all j).1 hj, seat j ((all j).1 hj), rfl⟩
  have o₁ : Orderly (rules r) s w₁ := Flow.orderly hρ (f₀.trans f₁) orderly_empty
  have ncs : cs ≠ [] := by rintro rfl; rw [lp] at lc; simp at lc; omega
  intro net every
  have rest (lines secrets lam ties) (links : List Four) (hl : links.length = B.quartets) : (∃ z₃ z₄ z₅ z₆, every (Run.seal id lines) (fun _ => ()) (s, d₂, sp₁, w₁, []) z₃ ∧
      every (Run.open id secrets lam) (fun _ => ()) z₃ z₄ ∧ every (.vouch id ⟨lines, secrets, lam, links, ties⟩) (fun _ => ()) z₄ z₅ ∧ net ((driver Γ ∅ r).after id T B) z₅ z₆ ∧
      ∀ i ∈ T, (some (taken T w₁ i), z₆) ∈ ((engine Γ ∅ r).own bad i (.passed id) z₆).support) ∧ ∀ j ∈ T, taken T w₁ j = quartetAt (out.held.map (portion (task (C := ∅) T B) j (κ j).σ)) := by
    let v : Transcript Γ := ⟨lines, secrets, lam, links, ties⟩
    let got (x : Run Γ) : Got (setup Γ ∅) := ⟨{ vals := said x }, 0, 0, (0, 0, 1, 0), 0, none⟩
    have long : (request B).A ≤ (got (.vouch id v)).body.vals.length := by
      show 4 * B.quartets ≤ (_ ++ _ : List _).length
      rw [List.length_append, (flat_links _).1, hl]; omega
    have : ∀ j, ∃ n₁ k₁ n₂ k₂ κ' st₃, j ∈ T → k₀ j (got (Run.seal id lines)) = .ask (.send n₁) k₁ ∧ k₁ (got (Run.open id secrets lam)) = .ask (.send n₂) k₂ ∧ (Calm n₁ ∧ n₁.echo = none) ∧ (Calm n₂ ∧ n₂.echo = none) ∧
        Hop₁ (k₂ (got (.vouch id v))) st₃ ∧ Trace (resume st₃) (post.map fun m => (m j, hub T B m j)) (.inl (some κ')) ∧ κ'.σ = (κ j).σ ∧ κ'.out.map (·.held) = (κ j).out.map (·.held) := fun j => by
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
    have ends (j) (hj : j ∈ T) : (κ' j).out = some ⟨code (id, v), outputs (task T B, cs)⟩ ∧ taken T w₁ j = quartetAt ((outputs (task (C := ∅) T B, cs)).map (portion (task (C := ∅) T B) j (κ' j).σ)) := by
      obtain ⟨a, ha, pa⟩ := lk₁.seat j hj
      obtain ⟨b, hb, pb⟩ := lk₅.seat j hj
      obtain yg | ⟨σ, sa⟩ := o₁.stage a (List.mem_of_getElem? ha)
      · have := yg.short; rw [pa.dg, lc, lp] at this; omega
      have h₀ := p₀.ge
      have h₁ : 0 ≤ past (task (C := ∅) T B, ⟨(got (Run.seal id lines)).body, fun _ => .inr 0, fun _ => [], 0⟩ :: cs) := by rw [past_cons (d := (_, cs))]; omega
      have h₂ := h₁.trans (lt_add_one _).le |>.trans_eq (past_cons (d := (_, _ :: cs)) (x := ⟨(got (Run.open id secrets lam)).body, fun _ => .inr 0, fun _ => [], 0⟩)).symm
      have h₃ := h₂.trans (lt_add_one _).le |>.trans_eq (past_cons (d := (_, _ :: _ :: cs)) (x := ⟨(got (.vouch id v)).body, fun _ => .inr 0, fun _ => [], 0⟩)).symm
      obtain ⟨g₁, g₂, g₃, -⟩ := grown h₀ (d' := b.dg) (by rw [pb.dg]) (by rw [pb.dg]; exact ((List.suffix_append [_, _, _] cs).trans (List.suffix_append ..)))
      obtain ⟨-, -, -, g₄⟩ := grown h₃ (d' := b.dg) (by rw [pb.dg]) (by rw [pb.dg]; exact List.suffix_append ..)
      rw [later_cons (d := (_, _ :: _ :: cs)) h₂, later_cons (d := (_, _ :: cs)) h₁, later_cons (d := (_, cs)) h₀,
        List.eq_nil_of_length_eq_zero (l := later (_, cs)) (by have := length_later h₀; omega)] at g₄
      obtain ⟨e, v₀, v₁, v₂, _, _, lt, o, -⟩ := (flow.stands hρ o₁ ha sa b hb).1.ended pb.kept (h₀.trans g₁)
      rw [lt] at g₄
      simp only [List.nil_append, List.cons_append, List.cons_prefix_cons] at g₄
      have same : outputs b.dg = outputs (task (C := ∅) T B, cs) := by unfold outputs wanted; rw [g₂, g₃, pb.dg]
      refine ⟨?_, ?_⟩
      · rw [o, same, ← g₄.2.2.1, show (wanted b.dg).A = 4 * links.length by rw [wanted, pb.dg, ord, hl]; rfl]
        exact congrArg (fun y => some (⟨y, _⟩ : Moulin.Engine.Results)) (List.drop_left' (flat_links links).1)
      · rw [taken, ha, Option.elim_some, sa.shares (by rw [pa.wait]; nofun) (pa.dg ▸ p₀), holding, pa.dg, pa.party, e]
    obtain ⟨e, w₆, c₆, told, sh⟩ := pass_path (bad := bad) (d := d₅) (sp := sp₄) (o := []) ne (flow.orderly hρ o₁) lk₅ (by simp) fun j hj => (ends j hj).1
    refine ⟨⟨_, _, _, _, t₂, t₃, t₄, Can.bind c₅ c₆, fun i hi => ?_⟩, fun j hj => ?_⟩
    · simp only [notMem_empty, if_false, q₄ i hi, Option.bind_eq_bind, Option.bind_some, List.nil_append, List.cons_append, List.find?_cons, told]
      rw [decide_eq_true ⟨v, rfl, rfl⟩, (ends i hi).2, ← sh i hi]
      exact (PMF.mem_support_pure_iff ..).2 rfl
    · have := (hs j hj).2.2.2.2.2.2.2
      rw [(ends j hj).1, (tr j hj).1] at this
      rw [(ends j hj).2, (hs j hj).2.2.2.2.2.2.1, show outputs _ = out.held from Option.some.inj this]
  refine ⟨(s, {}, fun _ => none, ⟨[], [], [], []⟩, []), (PMF.mem_support_map_iff ..).2 ⟨s, fixed_draws Moulin.Engine.crs ▸ hs, rfl⟩, _, _, taken T w₁, Can.bind c₀ (Can.bind c₁ c₂), t₁,
    fun g => ?_, fun lines secrets lam ties => (rest lines secrets lam ties _ (by simp)).1⟩
  rw [← values g]
  exact sum_congr rfl fun j hj => congrFun ((rest (fun _ => none) (fun _ => none) 0 (fun _ => none) (List.replicate _ 0) List.length_replicate).2 j hj) g
end OnEngine

end Glaze.Game.Joined
