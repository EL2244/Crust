import Sylvanite.Proof.Impl.BridgeSystem
import Sylvanite.Proof.Impl.Scheme
/-! The operations return. -/
open Aeneas Aeneas.Std sylvanite_bridge Result
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Bridge
variable {S K St Sk E X R : Type} {I : sylvanite_core.scheme.Scheme S K St Sk E} {J : sylvanite_core.error.Rand R}

theorem ends {α} {x : Result α} {p} (h : WP.spec x p) : Ends x := (WP.spec_imp_exists h).imp fun _ h => h.1

theorem drawn_ends {α} (d : ∀ r (n : Usize), n.val ≤ 2032 → Ends (J.draw r n)) {m : Result Usize} {f : Str → Result (core.result.Result α _)}
    (hm : Few m) (hf : ∀ c, Ends (f c)) (rng) : Ends (Std.bind m fun n => drawn J rng n f) := by
  obtain ⟨n, rfl, few⟩ := hm
  obtain ⟨⟨_ | c, r⟩, e⟩ := d rng n few <;> rw [bind_ok, drawn, e, bind_ok]
  · exact ⟨_, rfl⟩
  · obtain ⟨y, ey⟩ := hf c.deref
    simp only [ey, bind_ok]; exact ⟨_, rfl⟩

theorem named (label : Str) :
    Unknown label ∨ ∃ c s, Names label c ∧ sylvanite_core.scheme.shape c = ok (some s) := by
  obtain ⟨_ | c, e, h⟩ := WP.spec_imp_exists (Scheme.code_of_spec label)
  · exact .inl e
  · obtain ⟨_, -, sp⟩ := Scheme.naming.shape c ((h c).1 rfl).1
    obtain ⟨_, es, s, rfl, -⟩ := WP.spec_imp_exists sp
    exact .inr ⟨c, s, e, es⟩

theorem Are.slice {a l x} (p : Are a l) (m : x ∈ l) : ∃ s : Str, s.val = x := by
  rw [← p] at m
  obtain ⟨v, -, e⟩ := List.mem_map.1 m
  exact ⟨v.deref, by simpa using e⟩

theorem Are.tail {a x y l} (p : Are a (x :: y :: l)) : ∃ v : alloc.vec.Vec Buf, v.val.map (·.val) = l := by
  obtain ⟨v, -, ev⟩ := WP.spec_imp_exists (tail_spec a 2#usize)
  exact ⟨v, by rw [ev, List.map_drop, show a.val.map _ = _ from p]; rfl⟩

theorem moduleEnds (T : SchemeEnds I) (X : Type) : ModuleEnds I J X := by
  intro d t r input re
  obtain ⟨w, made⟩ := reached re
  have C := clientOps I J X
  have D := serverOps I J X
  have F := fresh I J
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases p : ∃ h : U64, Are input [le 8 h.val]
    · obtain ⟨h, p⟩ := p; exact ends (C.free t input h w p)
    · exact ⟨_, C.freeBad t input (not_exists.1 p)⟩
  · by_cases p : ∃ a, Are input [a]
    · obtain ⟨a, p⟩ := p
      obtain ⟨a, rfl⟩ := p.slice (x := a) (by simp)
      rcases named a with u | ⟨c, s, n, e⟩
      · exact ⟨_, (C.unknown t input a u).1 p⟩
      · exact ends (C.shape input a c s p n e)
    · exact ⟨_, (C.malformed t input).1 (not_exists.1 p)⟩
  · by_cases p : ∃ a b c, Are input [a, b, c]
    · obtain ⟨a, b, c, p⟩ := p
      obtain ⟨a, rfl⟩ := p.slice (x := a) (by simp)
      obtain ⟨b, rfl⟩ := p.slice (x := b) (by simp)
      obtain ⟨c, rfl⟩ := p.slice (x := c) (by simp)
      rcases named a with u | ⟨k, s, n, e⟩
      · exact ⟨_, (C.unknown t input a u).2 _ _ p⟩
      · obtain ⟨x, ex⟩ := (T.make k b c).1
        exact ends (C.validate t input a b c k x w p n ex)
    · exact ⟨_, (C.malformed t input).2 fun a b c q => p ⟨a, b, c, q⟩⟩
  · by_cases p : ∃ (k : U64) (info xs key : _), Are input (le 8 k.val :: info :: xs) ∧ look t k = some (.Key key)
    · obtain ⟨k, info, xs, key, p, lk⟩ := p
      obtain ⟨info, rfl⟩ := p.slice (x := info) (by simp)
      obtain ⟨xs, rfl⟩ := p.tail
      obtain ⟨_, _, _, m⟩ := made _ _ lk
      obtain ⟨⟨x, r'⟩, ex⟩ := drawn_ends d (T.key _ _ _ _ m).1 (fun c => ((T.key _ _ _ _ m).2 xs info c).1) r
      exact ends (C.blind t r input info k xs key r' x w p lk ((F.blind ..).trans ex))
    · exact ⟨_, C.blindBad t r input w fun k i xs key q l => p ⟨k, i, xs, key, q, l⟩⟩
  · by_cases p : ∃ (h : U64) (resp : _), Are input [le 8 h.val, resp]
    · obtain ⟨h, resp, p⟩ := p
      by_cases g : ∃ k st key, look t h = some (.State k st) ∧ look t k = some (.Key key)
      · obtain ⟨k, st, key, l1, l2⟩ := g
        obtain ⟨resp, rfl⟩ := p.slice (x := resp) (by simp)
        obtain ⟨_, _, _, m⟩ := made _ _ l2
        obtain ⟨_, _, xs, info, _, c, req, -, -, b⟩ := (made _ _ l1).2 key l2
        obtain ⟨⟨x, st'⟩, ex⟩ := ((T.key _ _ _ _ m).2 xs info c.deref).2 req st resp b
        exact ends (C.finalize t input resp h k st key x st' w p l1 l2 ex)
      · exact ends (C.finalizeGone t input h resp w p fun k st key a b => g ⟨k, st, key, a, b⟩)
    · exact ⟨_, C.finalizeBad t input fun h r q => p ⟨h, r, q⟩⟩
  · by_cases p : ∃ a, Are input [a]
    · obtain ⟨a, p⟩ := p
      obtain ⟨a, rfl⟩ := p.slice (x := a) (by simp)
      rcases named a with u | ⟨c, s, n, e⟩
      · exact ⟨_, (D.unknown t r input a u).1 p⟩
      · obtain ⟨⟨x, r'⟩, ex⟩ := drawn_ends d (T.make c a a).2.2.2.1 (fun b => (T.make c b b).2.2.2.2) r
        refine ends (D.generate r input a c r' x p n ((F.generate ..).trans ex) fun z hz => ?_)
        obtain ⟨_, _, -, -, h⟩ := drawn_inv ex
        obtain ⟨_, -, h⟩ := h z hz
        exact T.generated _ _ z.1 z.2 h
    · exact ⟨_, (D.malformed t r input w).1 (not_exists.1 p)⟩
  · by_cases p : ∃ a b, Are input [a, b]
    · obtain ⟨a, b, p⟩ := p
      obtain ⟨a, rfl⟩ := p.slice (x := a) (by simp)
      obtain ⟨b, rfl⟩ := p.slice (x := b) (by simp)
      rcases named a with u | ⟨k, s, n, e⟩
      · exact ⟨_, ((D.unknown t r input a u).2 _ p).1⟩
      · obtain ⟨x, ex⟩ := (T.make k b b).2.1
        refine ends (D.server t input a b k x w p n ex ?_)
        rintro z rfl
        obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, -⟩ := T.secret _ _ _ ex
        exact ⟨u, v, hu, hv⟩
    · exact ⟨_, ((D.malformed t r input w).2.1 fun a b q => p ⟨a, b, q⟩).1⟩
  · by_cases p : ∃ (k : U64) (a b key : _), Are input [le 8 k.val, a, b] ∧ look t k = some (.Secret key)
    · obtain ⟨k, a, b, key, p, lk⟩ := p
      obtain ⟨a, rfl⟩ := p.slice (x := a) (by simp)
      obtain ⟨b, rfl⟩ := p.slice (x := b) (by simp)
      obtain ⟨_, _, m⟩ := made _ _ lk
      obtain ⟨x, ex⟩ := (T.secret _ _ _ m).2.2 b a
      exact ends (D.blindEvaluate t input a b k key x w p lk ex)
    · exact ⟨_, (D.malformed t r input w).2.2.1 fun k a b key q l => p ⟨k, a, b, key, q, l⟩⟩
  · by_cases p : ∃ a b, Are input [a, b]
    · obtain ⟨a, b, p⟩ := p
      obtain ⟨a, rfl⟩ := p.slice (x := a) (by simp)
      obtain ⟨b, rfl⟩ := p.slice (x := b) (by simp)
      rcases named a with u | ⟨k, s, n, e⟩
      · exact ⟨_, ((D.unknown t r input a u).2 _ p).2⟩
      · obtain ⟨x, ex⟩ := (T.make k b b).2.2.1
        exact ends (D.evaluator t input a b k x w p n ex)
    · exact ⟨_, ((D.malformed t r input w).2.1 fun a b q => p ⟨a, b, q⟩).2⟩
  · by_cases p : ∃ (k : U64) (a b key : _), Are input [le 8 k.val, a, b] ∧ look t k = some (.Eval key)
    · obtain ⟨k, a, b, key, p, lk⟩ := p
      obtain ⟨a, rfl⟩ := p.slice (x := a) (by simp)
      obtain ⟨b, rfl⟩ := p.slice (x := b) (by simp)
      obtain ⟨_, _, m⟩ := made _ _ lk
      obtain ⟨x, ex⟩ := T.eval _ _ _ b a m
      exact ends (D.evaluate t input a b k key x w p lk ex)
    · exact ⟨_, (D.malformed t r input w).2.2.2 fun k a b key q l => p ⟨k, a, b, key, q, l⟩⟩

end Sylvanite.Impl.Bridge
