import Refine.MoulinHelped.Statement.Open
import Refine.MoulinHelped.Reaches
import MoulinHelped.Witness.Events.All
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Common Aeneas.Std moulin_majority
variable {G : Setup} {k : Kit G} {X : Tables} {u : Fin 2 → Fin 64 → Fin 256} {w : World G}

theorem after_eq {β : Type} {r : Result β} {x : β} (h : r = .ok x) (f) : w.after r f = f x := h ▸ after_ok ..
theorem committees : TakesCommittees k X u w := fun ρ y c f new ne hon bad rd => by
  simp only [World.move, World.register]
  rw [if_pos ⟨f, new, ne, fun j hj => by
    split_ifs with b
    exacts [bad j (mem_inter.2 ⟨hj, b⟩), hon j (mem_sdiff.2 ⟨hj, b⟩)]⟩, after_eq rd]
theorem tasks : TakesTasks k X u w := fun j hj task len ρ y c nm => by
  refine ⟨fun k1 room led home s m e => ?_, fun x held => ⟨fun k1 k3 home s m e => ?_, fun ρ' y' c' k3 room nm' ne =>
    have k1 : part task 1 ≠ [1] := by rw [k3]; decide
    ⟨fun home s m e => ?_, fun home s m e => ?_⟩⟩⟩ <;> simp only [World.move]
  · rw [if_pos ⟨hj, len, fun _ => room, fun _ => led⟩]
    unfold World.start; erw [nm]; dsimp only
    rw [if_pos k1, if_pos home]; erw [after_eq e]
  · rw [if_pos ⟨hj, len, fun a => (a.elim k1 k3).elim, fun a => (k1 a.1).elim⟩]
    unfold World.start; erw [nm]; dsimp only
    rw [if_neg k1]; erw [held]; dsimp only
    rw [if_pos k3, if_pos home]; erw [after_eq e]
  · rw [if_pos ⟨hj, len, fun _ => room, fun a => (k1 a.1).elim⟩]
    unfold World.start; erw [nm]; dsimp only
    rw [if_neg k1]; erw [held, nm']; dsimp only
    rw [if_neg (not_not.2 k3), if_neg ne, if_pos home]; erw [after_eq e]
  · rw [if_pos ⟨hj, len, fun _ => room, fun a => (k1 a.1).elim⟩]
    unfold World.start; erw [nm]; dsimp only
    rw [if_neg k1]; erw [held, nm']; dsimp only
    rw [if_neg (not_not.2 k3), if_neg ne, if_neg (home ▸ ne), if_pos home]; erw [after_eq e]
theorem replies : TakesReplies k X u w := fun c e he y len new => by
  have go : (World.move k X u (.reply c y) w).1 = (w.round X c e (e.id.getD (List.ofFn (X.call (.hash (sessionInput e.task y))))) y (arr _ (u 0))).1 := by
    simp only [World.move, if_pos len, World.reply, he]
    rw [if_neg fun ⟨a, e', m, p, q⟩ => new a e' m p (by rw [q, a]; rfl)]
  dsimp only; rw [go]
  rcases e with ⟨j, t, base, st, i⟩
  cases st <;> simp only [World.round]
  case key | move | batch => rintro s m (h | ⟨x, h⟩) <;> erw [after_eq h]
  case signs | briefs =>
    rintro p ⟨⟨_, _, _, _, _⟩, hb, rfl⟩ ⟨s, b⟩ m h
    rw [Option.mem_def.1 hb]
    rcases h with h | ⟨x, h⟩ <;> dsimp only <;> erw [after_eq h]
theorem requests : TakesRequests k X u w := fun c e b he st request len => by
  rcases e with ⟨j, t, base, st', i⟩
  obtain rfl : st' = .ready b := st
  simp only [World.move, if_pos len, World.sign, he]
  split_ifs with a r r' <;> intro s m b' h <;> first | erw [after_eq h] | simp_all
theorem hands : Hands := fun _ _ _ _ _ => ⟨committees, tasks, replies, requests⟩

theorem unexcused : Unexcused := fun bits => by
  obtain ⟨G, k, r, d, before, reqs, rounds, w₀, w₁, w, key, s, y, τ, m, request, ks, ν, cz, img, sent, p, σ,
    ⟨ok, laid, -⟩, ⟨three, all, -, none⟩, -, -, ⟨-, pm, -⟩, -, -, -, -, ⟨acc, -⟩, ⟨no, ⟨x, hx, v, rd⟩, -⟩, -⟩ := MoulinHelped.signs bits
  have home (p : Party G) : G.committee p = key.committee := (mem_filter.1 (show p ∈ G.members key.committee from all ▸ mem_univ p)).2
  have dense := laid.dense key.committee
  rw [all, show #(univ : Finset (Party G)) = 3 from (card_fin _).trans three] at dense
  have pt (n) (h : n ∈ Icc 1 3) : ∃ p : Party G, G.point p = n := let ⟨p, _, e⟩ := mem_image.1 (dense ▸ h); ⟨p, e⟩
  obtain ⟨i, hi⟩ := pt 1 (by decide); obtain ⟨j, hj⟩ := pt 2 (by decide); obtain ⟨h, hh⟩ := pt 3 (by decide)
  have inj {a b : Party G} (e : G.point a = G.point b) : a = b :=
    (laid.ok.2 key.committee).1.injOn (by rw [all]; exact mem_coe.2 (mem_univ _)) (by rw [all]; exact mem_coe.2 (mem_univ _)) e
  let task := encode [[], [], [], [], [], [], counted [1, 2]]
  have p6 : part task 6 = counted [1, 2] := by rw [part, ByteMove.Run.Ideal.decode_short (by simp) (by decide)]; rfl
  have keep (p : Party G) : World.keepers (⟨p, task, some x, .ended, Option.none⟩ : Session G) = {i, j} := by
    ext a
    have : G.point a ∈ Icc 1 3 := dense ▸ mem_image_of_mem _ (mem_univ a)
    simp only [World.keepers, p6, home, all, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [mem_Icc] at this
    have e (b : Party G) : a = b ↔ G.point a = G.point b := ⟨congrArg _, inj⟩
    rw [e, e, hi, hj]
    obtain ⟨l, r⟩ := this
    generalize G.point a = n at *
    interval_cases n <;> decide
  have ne {a b : Party G} {m n} (u : G.point a = m) (v : G.point b = n) (w : m ≠ n := by decide) : a ≠ b := fun e => w (by rw [← u, ← v, e])
  refine ⟨G, k, r, d, w, x, no, task, request, σ, h, i, j, ok, laid, none, hx, keep, ne hh hi, ne hh hj, ne hi hj, fun b => ⟨⟨x, hx, key, v, rd, ?_, ?_⟩, ?_⟩⟩
  · rw [pm, fixed_ev _ (verify_noDraw ..)]
    rw [Correct.Accepted, KeyOnly.accepts, Hop.fixed_bind, fixed_ev _ (verify_noDraw ..), PMF.pure_bind, Hop.fixed_pure] at acc
    exact congrArg _ (eq_true ((pure_inj' acc).mpr trivial).1)
  · intro e he z _ _ each
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he each
    obtain ⟨e', he', pj, -⟩ := each j (by rcases he with rfl | rfl <;> simp [keep, none])
    rcases he' with rfl | rfl
    exacts [((ne hh hj : h ≠ j) pj).elim, ((ne hi hj : i ≠ j) pj).elim]
  · rintro ⟨x', hx', key', v', rd', -, un⟩
    cases hx.symm.trans hx'
    have := un (⟨i, task, some x, .ended, Option.none⟩, request) List.mem_cons_self x rfl rfl fun a ha => by
      rw [keep] at ha
      rcases mem_insert.1 (mem_sdiff.1 ha).1 with rfl | ha
      · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, (mem_singleton.1 ha).symm, rfl⟩
    cases b
    exacts [this rfl, this key' v' rd' rfl]
theorem whole : Whole := fun G X w ok h root => by
  obtain ⟨s, hs⟩ := not_not.1 fun n => h ⟨root, n⟩
  refine ⟨s, fun n hn x hx e => ?_⟩
  obtain ⟨key, v, rd, a, -, b, c, d, -, -, all⟩ := hs n hn x hx e
  refine ⟨fun no _ at' => ⟨x, at', key, v, rd, a, b⟩, key, fun j => MoulinMajority.curve (G.f key.committee) c (G.point j), ⟨v, rd⟩, fun S hS f => ⟨fun j hj => all j (hS hj), ?_⟩⟩
  rwa [MoulinHelped.Witness.Events.at_zero ok hS f fun _ _ => rfl]
end Refine.Helped
namespace Refine.MoulinHelped
/-- The game on the code answers committees, tasks, rounds and requests with the message of the code. -/
theorem hands : Refine.Helped.Hands := Refine.Helped.hands
/-- Control: starts by a helper and by one of two honest signers excuse nothing. -/
theorem unexcused : Refine.Helped.Unexcused := Refine.Helped.unexcused
/-- What the event on key consistency says. -/
theorem whole : Refine.Helped.Whole := Refine.Helped.whole
end Refine.MoulinHelped
