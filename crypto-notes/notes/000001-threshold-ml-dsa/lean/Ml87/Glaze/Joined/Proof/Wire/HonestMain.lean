import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Relay
import Ml87.Glaze.Joined.Proof.Wire.HonestSeats
import Ml87.Glaze.Joined.Proof.Runs.OnEngine
-- A copy of `Glaze.Joined.Proof.Wire.HonestMain` at the constants of ML-DSA-87.
/-! # The engine on real messages can be played, and the protocol signs on it -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire.Honest
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin.Engine (Sent Got lawD Echo Crs)
open Glaze.Game.OnWire (desk)

attribute [local irreducible] Moulin.Engine.crs MoulinUnaided.EngineWire.matrix Common.each in
theorem constants_mem {G : Moulin.Engine.Setup} {s : Crs G} (hs : s ∈ (Moulin.Engine.distM 0 Moulin.Engine.crs).support) (hW : s.W = 0) :
    s ∈ (fixed (fun _ => ()) (MoulinUnaided.EngineWire.constants : Common.Closed _)).support := by
  have path {β : Type} {p : Common.Closed β} {a} (h : MoulinUnaided.EngineWire.Witness.Path (fun _ => ()) p a) : a ∈ (fixed (fun _ => ()) p).support := by
    induction h with
    | ret a => exact (PMF.mem_support_pure_iff ..).2 rfl
    | draw b hb _ ih => exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih⟩
    | ask _ ih => exact ih
  refine path ((MoulinUnaided.EngineWire.Witness.path_draws _ s hs).bind (.bind (a := 0) (.sample MoulinUnaided.EngineWire.Witness.matrices_zero) ?_))
  have : (fun j => Moulin.Engine.nth (0 : MoulinUnaided.EngineWire.Matrices) (G.point j - 1)) = s.W := by rw [hW]; funext j; unfold Moulin.Engine.nth; split_ifs <;> rfl
  rw [this]; exact .ret _
theorem playable : Playable := @fun _ Γ Φ r id T B onl hr hT size row blocks file acc bad _ l nd all x hx => by
  obtain ⟨hG, two⟩ := setup_fine onl.1
  have ord : order (task (C := ∅) T B) = B := order_task row blocks file
  have ne : T.Nonempty := card_pos.1 (by omega)
  have ok : (task (C := ∅) T B).Ok := ⟨nofun, fun _ _ => mem_filter.2 ⟨mem_univ _, rfl⟩, hT, le_rfl, by norm_num, dvd_rfl⟩
  have sv : Served (task (C := ∅) T B) := ⟨by rw [ord]; exact size, by rw [ord]; exact acc⟩
  have hL : layout (task (C := ∅) T B) = (request B).layout True _ := by rw [layout, ord, eq_true sv]
  have hρ : (rules (Γ := Γ) (C := ∅) r).Ok := fits Γ ∅
  have hR : (request B).R ≤ 18 := by
    have : ∀ L ∈ lines, L.chain ≤ 14 := by decide
    have := this _ (onl.2 B.row); have : (request B).w.toNat ≤ 1 := Bool.toNat_le _
    unfold Request.R; rw [show (request B).n = (Γ.line B.row).chain from rfl]; omega
  obtain ⟨z, hz⟩ := pool_values (t := task (C := ∅) T B) acc ne hx
  obtain ⟨s, hs, hW, ms, κ, out, y, len, calm, hy, ho, sums, tr⟩ := relayed_paths (L := layout (task T B)) hG ok rfl (hρ _ ok) (n := (request B).R + 3) (hL ▸ plain acc hR rfl) (z := z)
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
      (c : ∀ m ∈ p, ∃ e, ∀ j ∈ T, Calm (m j) ∧ (m j).echo = e) : OnEngine.Alive y ∧ ∀ m ∈ p.head?, bodyOf y = (m j).body := by
    obtain ⟨m, p, rfl⟩ := List.exists_cons_of_ne_nil n
    obtain ⟨_, rfl, -⟩ := resume_cons t
    exact ⟨⟨nofun, fun _ e => by cases e; exact ((c m (.head _)).choose_spec j hj).1⟩, fun _ e => by cases e; rfl⟩
  have npre : pre ≠ [] := by rintro rfl; simp at lp; omega
  have npost : post ≠ [] := by rintro rfl; cases lq
  have R' : (request (order (task (C := ∅) T B))).R = (request B).R := by rw [ord]
  have hS : #T ≤ 256 := by
    have : Γ.ρ.N ≤ 128 := by have := onl.1; revert this; generalize Γ.ρ = ρ; revert ρ; decide
    exact (card_le_univ _).trans (by simpa using this.trans (by norm_num))
  have silent (j) (hj : j ∈ T) : echoOf (st₀ j) = none := by
    have q := script_party (Moulin.Engine.scene (rules r) s (task T B)) rfl (deep_layout _) j (x₀ j) _ (hops_next (firsts j hj).1)
    obtain e | ⟨m, k, e, q, -⟩ := q
    exacts [absurd e (living hj (firsts j hj).2 npre fun m hm => sub (.inl hm)).1.1, by rw [e]; exact q]
  let u₀ : Stand Φ := ⟨desk s, ⟨[], [], 0⟩, [], .init _⟩
  obtain ⟨zA, uA, cA, begun, lenA, dA, nA, tA, pA, oA, fA⟩ := start_path (bad := bad) (st := st₀) onl ok ((card_le_univ _).trans (by simpa using hr)) hW
    (fun j hj => ⟨_, (tails j hj).1, (firsts j hj).1, (living hj (firsts j hj).2 npre fun m hm => sub (.inl hm)).1⟩) _ [] {} u₀ rfl rfl rfl rfl nofun
  obtain ⟨yB, zB, uB, cB, evB, put, sentB, dB, pB, oB, fB⟩ := begin_path (r := r) (s := s) (bad := bad) onl silent _ zA uA (fun _ => none) (sort_nodup T (· ≤ ·)) (fun j => (mem_sort _).1)
    (tA ▸ ⟨nofun, nofun, fun _ => rfl, nofun⟩) lenA fun j hj => by rw [if_pos ((mem_sort _).2 hj)]; exact ⟨begun j hj, congrFun nA _⟩
  obtain ⟨e₀, ce₀⟩ := sub (.inr (.inl rfl))
  obtain ⟨y₁, z₁, u₁, cs, v₁, c₁, lk₁, -, lc, k₁, f₁, eo₁, rd⟩ := relay_path (r := r) (s := s) (bad := bad) onl hS (fin := fun j => .inr (m₀ j, k₀ j))
    (fun j hj => ⟨nofun, fun _ e => by cases e; exact (ce₀ j hj).1⟩) pre (List.range (3 + (request B).R)) [] st₀ _ zB uB yB (by rw [List.length_range, lp]) ⟨evB, pB ▸ pA, fun _ _ _ => rfl, put⟩ sentB
    (fun j hj => (firsts j hj).2) (fun m hm => sub (.inl hm)) (.inr (by simp only [past, R', lp, List.length_nil]; omega))
  rw [List.append_nil] at lk₁
  have p₀ : past (task (C := ∅) T B, cs) = 0 := by simp only [past, R', lc, lp]; omega
  have desk₁ : zB.toDesk = {} := dB.trans dA
  obtain ⟨z₂, c₂, r₂, n₂, tk, seat⟩ := seat_path (r := r) (s := s) (bad := bad) (u := u₁) (id := id) sv _ z₁ (sort_nodup T (· ≤ ·))
    (fun j hj => ⟨(mem_sort _).1 hj, (lk₁.put j ((mem_sort _).1 hj)).record, rd npre (by simp only [past, R', lp, List.length_nil]; omega) j ((mem_sort _).1 hj), by rw [k₁.2.1, desk₁]⟩) (by rw [k₁.1, desk₁]; nofun)
  have tk := tk (.inl (List.ne_nil_of_mem ((mem_sort _).2 ne.choose_spec)))
  have seat (j) (hj : j ∈ T) := seat j (.inl ((mem_sort _).2 hj))
  have lk₂ : Lined T B z₂ u₁ cs (fun j => .inr (m₀ j, k₀ j)) v₁ := ⟨lk₁.even, lk₁.passed, lk₁.zero, fun j hj => (lk₁.put j hj).keep rfl rfl rfl (by rw [r₂]) (by rw [n₂])⟩
  obtain ⟨K₁, pk₁, before⟩ := (show Can r s bad ((driver Φ r).before id T B) {} u₀ () z₂ u₁ from cA.bind (cB.bind (c₁.bind c₂))) (fun _ => none) (fun _ => none) nofun
  obtain ⟨sp₁, t₁, q₁⟩ := take_turns (r := r) (s := s) (bad := bad) ord lk₂ tk K₁ l (fun _ => none) nd fun j hj => ⟨(all j).1 hj, seat j ((all j).1 hj), rfl⟩
  have o₁ : Sound r s u₁.D (sheet u₁.p) := (((fA.trans fB).trans f₁) sound_start).1
  have store : u₁.o = [] := eo₁.trans (oB.trans oA)
  have ncs : cs ≠ [] := by rintro rfl; rw [lp] at lc; simp at lc; omega
  have quiet (j) (hj : j ∈ T) : (m₀ j).echo = none := by
    obtain ⟨a, ha, pa⟩ := (lk₂.put j hj).run
    obtain yg | ⟨σ, sa⟩ := o₁.orderly.stage a (List.mem_of_getElem? ha)
    · have := yg.short; rw [pa.dg, lc, lp] at this; omega
    · exact (sa.waits pa.wait (pa.dg ▸ p₀.ge) (by rw [pa.dg, p₀]; norm_num)).1
  intro net every
  have rest (lines secrets lam ties) (links : List Four) (hl : links.length = B.quartets) : (∃ z₃ z₄ z₅ z₆, every (Run.seal id lines) (fun _ => ()) (s, z₂, sp₁, u₁.pack K₁) z₃ ∧
      every (Run.open id secrets lam) (fun _ => ()) z₃ z₄ ∧ every (.vouch id ⟨lines, secrets, lam, links, ties⟩) (fun _ => ()) z₄ z₅ ∧ net ((driver Φ r).after id T B) z₅ z₆ ∧
      ∀ i ∈ T, (some (taken T u₁ i), z₆) ∈ ((wired Φ r).own bad i (.passed id) z₆).support) ∧ ∀ j ∈ T, taken T u₁ j = quartetAt (out.held.map (portion (task (C := ∅) T B) j (κ j).σ)) := by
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
    obtain ⟨sp₃, z₃, u₃, v₃, K₃, -, pk₃, t₃, q₃, lk₃, -, f₃, eo₃, d₃, -⟩ := say_round (r := r) (s := s) (bad := bad) (x := Run.seal id lines) (a := ()) (pre := []) (st' := fun j => .inr (n₁ j, k₁ j)) onl hS
      (by intro i z sp w c a b; simp only [notMem_empty, if_false, a, b]; rfl) lk₂ ncs
      (fun j hj => ⟨_, _, rfl, (ce₀ j hj).1, quiet j hj, (hs j hj).1 ▸ .fly .., nofun, fun _ e => by cases e; exact (hs j hj).2.2.1.1⟩) nd all seat (fun j hj => (q₁ j).trans (if_pos ((all j).2 hj))) pk₁
    obtain ⟨sp₄, z₄, u₄, v₄, K₄, -, pk₄, t₄, q₄, lk₄, -, f₄, eo₄, d₄, -⟩ := say_round (r := r) (s := s) (bad := bad) (x := Run.open id secrets lam) (a := ()) (st' := fun j => .inr (n₂ j, k₂ j)) onl hS
      (by intro i z sp w c a b; simp only [notMem_empty, if_false, a, b]; rfl) lk₃ nofun
      (fun j hj => ⟨_, _, rfl, (hs j hj).2.2.1.1, (hs j hj).2.2.1.2, (hs j hj).2.1 ▸ .fly .., nofun, fun _ e => by cases e; exact (hs j hj).2.2.2.1.1⟩) nd all (by rw [d₃]; exact seat) q₃ pk₃
    obtain ⟨sp₅, z₅, u₅, v₅, K₅, y₅, pk₅, t₅, q₅, lk₅, sent₅, f₅, eo₅, -, box⟩ := say_round (r := r) (s := s) (bad := bad) (x := .vouch id v) (a := ()) (st' := st₃) onl hS
      (by intro i z sp w c a b; simp only [notMem_empty, if_false, a, b]; rfl) lk₄ nofun
      (fun j hj => ⟨_, _, rfl, (hs j hj).2.2.2.1.1, (hs j hj).2.2.2.1.2, (hs j hj).2.2.2.2.1, (live j hj).1⟩) nd all (by rw [d₄, d₃]; exact seat) q₄ pk₄
    obtain ⟨yF, cF, got'⟩ := fetch_path (r := r) (s := s) (bad := bad) (z := z₅) (u := u₅) (T.sort (· ≤ ·)) fun _ => none
    obtain ⟨y₆, z₆, u₆, cs', v₆, c₆, lk₆, sent₆, -, -, f₆, eo₆, -⟩ := relay_path (r := r) (s := s) (bad := bad) onl hS (fin := fun j => .inl (some (κ' j))) (fun j hj => ⟨nofun, nofun⟩) post (List.range 4) _ st₃ v₅
      z₅ u₅ yF (by rw [List.length_range, lq]) lk₅ (fun j hj => (got' j (.inl ((mem_sort _).2 hj))).trans ((box ⟨v, rfl⟩ j hj).trans (sent₅ j hj))) (fun j hj => (hs j hj).2.2.2.2.2.1)
      (fun m hm => sub (.inr (.inr hm))) (.inl (by simp only [past, List.length_cons] at p₀ ⊢; omega))
    have flow : Flow r s u₁ u₆ := ((f₃.trans f₄).trans f₅).trans f₆
    have ends (j) (hj : j ∈ T) : (κ' j).out = some ⟨code (id, v), outputs (task T B, cs)⟩ ∧ taken T u₁ j = quartetAt ((outputs (task (C := ∅) T B, cs)).map (portion (task (C := ∅) T B) j (κ' j).σ)) := by
      obtain ⟨a, ha, pa⟩ := (lk₂.put j hj).run
      obtain ⟨b, hb, pb⟩ := (lk₆.put j hj).run
      obtain ⟨_, hb', -, keep⟩ := (flow o₁).2 _ a ha
      cases hb.symm.trans hb'
      obtain yg | ⟨σ, sa⟩ := o₁.orderly.stage a (List.mem_of_getElem? ha)
      · have := yg.short; rw [pa.dg, lc, lp] at this; omega
      have h₀ := p₀.ge
      have h₁ : 0 ≤ past (task (C := ∅) T B, ⟨(got (Run.seal id lines)).body, fun _ => .inr 0, fun _ => [], 0⟩ :: cs) := by rw [past_cons (d := (_, cs))]; omega
      have h₂ := h₁.trans (lt_add_one _).le |>.trans_eq (past_cons (d := (_, _ :: cs)) (x := ⟨(got (Run.open id secrets lam)).body, fun _ => .inr 0, fun _ => [], 0⟩)).symm
      have h₃ := h₂.trans (lt_add_one _).le |>.trans_eq (past_cons (d := (_, _ :: _ :: cs)) (x := ⟨(got (.vouch id v)).body, fun _ => .inr 0, fun _ => [], 0⟩)).symm
      obtain ⟨g₁, g₂, g₃, -⟩ := grown h₀ (d' := b.dg) (by rw [pb.dg]) (by rw [pb.dg]; exact ((List.suffix_append [_, _, _] cs).trans (List.suffix_append ..)))
      obtain ⟨-, -, -, g₄⟩ := grown h₃ (d' := b.dg) (by rw [pb.dg]) (by rw [pb.dg]; exact List.suffix_append ..)
      rw [later_cons (d := (_, _ :: _ :: cs)) h₂, later_cons (d := (_, _ :: cs)) h₁, later_cons (d := (_, cs)) h₀,
        List.eq_nil_of_length_eq_zero (l := later (_, cs)) (by have := length_later h₀; omega)] at g₄
      obtain ⟨e, v₀, v₁, v₂, _, _, lt, o, -⟩ := (keep σ sa).ended pb.kept (h₀.trans g₁)
      rw [lt] at g₄
      simp only [List.nil_append, List.cons_append, List.cons_prefix_cons] at g₄
      have same : outputs b.dg = outputs (task (C := ∅) T B, cs) := by unfold outputs wanted; rw [g₂, g₃, pb.dg]
      refine ⟨?_, ?_⟩
      · rw [o, same, ← g₄.2.2.1, show (wanted b.dg).A = 4 * links.length by rw [wanted, pb.dg, ord, hl]; rfl]
        exact congrArg (fun y => some (⟨y, _⟩ : Moulin.Engine.Results)) (List.drop_left' (flat_links links).1)
      · rw [taken, ha, Option.elim_some, sa.shares (by rw [pa.wait]; nofun) (pa.dg ▸ p₀), holding, pa.dg, pa.party, e]
    obtain ⟨e, u₇, c₇, eo₇, told, sh⟩ := pass_path (bad := bad) ne hS (flow o₁).1.orderly lk₆ sent₆ (by simp) fun j hj => (ends j hj).1
    obtain ⟨K₇, -, after⟩ := (show Can r s bad ((driver Φ r).after id T B) z₅ u₅ () z₆ u₇ from cF.bind (c₆.bind c₇)) sp₅ K₅ pk₅
    refine ⟨⟨_, _, _, (s, z₆, sp₅, u₇.pack K₇), t₃, t₄, t₅, after, fun i hi => ?_⟩, fun j hj => ?_⟩
    · simp only [notMem_empty, if_false, q₅ i hi, Stand.pack, eo₇, eo₆, eo₅, eo₄, eo₃, store, Option.bind_eq_bind, Option.bind_some, List.nil_append, List.cons_append, List.find?_cons, told]
      rw [decide_eq_true ⟨v, rfl, rfl⟩, (ends i hi).2, ← sh i hi]
      exact (PMF.mem_support_pure_iff ..).2 rfl
    · have := (hs j hj).2.2.2.2.2.2.2
      rw [(ends j hj).1, (tr j hj).1] at this
      rw [(ends j hj).2, (hs j hj).2.2.2.2.2.2.1, show outputs _ = out.held from Option.some.inj this]
  refine ⟨(s, {}, fun _ => none, u₀.pack fun _ => none), (PMF.mem_support_map_iff ..).2 ⟨s, constants_mem hs hW, rfl⟩, _, _, taken T u₁, before, t₁,
    fun g => ?_, fun lines secrets lam ties => (rest lines secrets lam ties _ (by simp)).1⟩
  rw [← values g]
  exact sum_congr rfl fun j hj => congrFun ((rest (fun _ => none) (fun _ => none) 0 (fun _ => none) (List.replicate _ 0) List.length_replicate).2 j hj) g
theorem signs : Signs := @fun _ Γ Φ r oneKey d Qa Qs kept J last R pos lines spec sound long fits B hl runs row ok =>
  signsDriven Γ _ _ oneKey d Qa Qs kept J last R pos lines spec sound long fits B hl fun _ => playable Γ Φ r _ _ _ lines runs ((Joined.Run.lines_signers _ (lines.2 _)).2.1.trans fits.1.ge) fits.1 row
    (by
      have a : J.B.blocks * 2 ≤ J.B.size := Nat.mul_le_mul_left _ ((by decide +kernel : ∀ L ∈ Joined.lines, 2 ≤ L.K) _ (lines.2 _))
      have b := fits.2.1
      show J.B.blocks < _; omega) rfl ok

end Glaze.Game.Joined.OnEngine.Wire.Honest
