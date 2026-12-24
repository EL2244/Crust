import NistP.GoSmall.Asm.Frames
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
/-! # double384 and double521 -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Trace Trace.Trios SmallBase
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

variable {env : Env} {p : Program} {m : ℕ} {K : Kind} {table : Trie Fn} {c : String} {width : ℕ} {range : ℕ → List (ℤ × ℤ)}

theorem lost_mem {L l i k} (hi : i ∈ l) (hk : k < L) : 192 + 680 * k + i ∈ lost L l := List.mem_flatMap.2 ⟨i, hi, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩
theorem spills_mem {i} (a : 36 ≤ i) (b : i < 186) : i ∈ spills := List.mem_range'_1.2 ⟨a, b⟩
theorem places_el {S : Seg} {z : Where} {s : State} {b j i cl} (a : S.stride = 680) (e : z.o b + j = 192 + i) : (S.places (.plane b j)).map (z.get s) = (el S.limbs i cl).cells.map (word s.mem z.w) := by
  simp only [Seg.places, el, inPlanes, List.map_map, a]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp, Nat.add_comm 2, Where.get]; congr 1; omega

theorem chained_mem {L ch ins outs i k cl more} (h : el L i cl ∈ outs) (hk : k < L) : 192 + 680 * k + i ∈ (chained ch ins outs ++ more).flatMap (·.1.cells) := by
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
  exact List.mem_flatMap.2 ⟨(_, .chain ch ins j), List.mem_append_left _ (List.mem_map.2 ⟨(_, j), List.mem_zipIdx_iff_getElem?.2 (e ▸ List.getElem?_eq_getElem hj), rfl⟩), List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩

theorem aside_sees {first st j r} (h : r ∈ Kind.aside first) (f : 36 ≤ first) (w : st = true → r.2.2) (a : r.1 ≤ j) (b : j < r.2.1) : 36 ≤ j ∧ j < 186 ∨ st = false ∧ j = 186 := by
  simp only [Kind.aside, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> dsimp only at a b w
  exacts [.inl ⟨a, by omega⟩, .inl ⟨by omega, by omega⟩, .inl ⟨by omega, by omega⟩, .inr ⟨by simpa using w, by omega⟩]
theorem aside_fits {first r} (h : r ∈ Kind.aside first) (f : first < 185) : r.2.1 ≤ 190 ∧ r.1 < r.2.1 := by
  simp only [Kind.aside, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- The state of a doubling. -/
def planeAt (q : Plane (ZMod m)) : Known m := [(.plane 0 4, 17, q.σ), (.plane 0 5, 17, q.η), (.plane 0 6, 17, q.t), (.plane 0 7, 17, q.w + q.σ)]

theorem doubleHead_eval (w : W) (a n : ℕ) : (total Kind.doubleHead).fn 0 [w, .ofNat 64 a, .ofNat 64 n] = [w, w + .ofNat 64 (8 * (192 + a)) + 0, .ofNat 64 n] := by
  have : w + .ofNat 64 (8 * a) + .ofNat 64 1536 = w + .ofNat 64 (8 * (192 + a)) + 0 := by rw [plus, show 8 * a + 1536 = 8 * (192 + a) by omega]; exact (BitVec.add_zero _).symm
  rw [← this, ← shl3]
  simp only [total, Kind.doubleHead, Kind.o, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, List.foldl, List.map, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
  simp; rfl

theorem double_next {turn backs} (u : Plane (ZMod m)) (h : u.e = u.w - u.t) : ∀ y ∈ planeAt ((ring m).double u), y ∈ next (K.doubleRound turn backs 1) (fun _ => 17) (fun f => formula (f - K.fns))
    (next (K.doubleRound turn backs 0) (fun _ => 17) (fun f => formula (f - K.fns)) (planeAt u)) := fun y hy => List.mem_append_left _ <| by
  simp only [Kind.doubleRound, Kind.products, Kind.doubling, List.getD_cons_succ, List.getD_cons_zero, List.zipIdx, List.map, Nat.add_assoc, Nat.add_sub_cancel_left, next]
  show y ∈ [(El.plane 0 4, 17, (u.w + u.σ - u.σ - u.t) * u.σ * (u.w + u.σ - u.σ - u.t) ^ 2), (.plane 0 5, 17, ((u.w + u.σ - u.σ - u.t) * u.σ - (u.w + u.σ - u.σ) ^ 2) * u.η),
    (.plane 0 6, 17, ((u.w + u.σ - u.σ - u.t) * u.σ - (u.w + u.σ - u.σ) ^ 2) ^ 2), (.plane 0 7, 17, ((u.w + u.σ - u.σ - u.t) * u.σ - (u.w + u.σ - u.σ) ^ 2) * u.t ^ 2)]
  convert hy using 1
  simp only [planeAt, Ops.double, ring, h, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem double_ok (hl : Loaded env p) (hF : Inlines (meaning table) table) {label entry turn backs} (lab : p.labels.lookup label = some entry) (L9 : K.limbs ≤ 9)
    (h : ∀ S ∈ K.doubleAt entry turn backs, S.Passes p table) (M : ∀ i < 26, Maps (vector c K.limbs width range) m ((meaning table).fn (K.fns + i)) (classes i) 17 (formula i)) :
    Performs env p label (abi K.sve) (vector c K.limbs width range) m "double" := by
  set V := vector c K.limbs width range with hV
  simp only [Kind.doubleAt, List.forall_mem_cons] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := h
  let a (g : Shown) := g.args.getD 0 0
  let n (g : Shown) := g.args.getD 1 0
  let z (g : Shown) := g.at V.size fun _ => 192 + a g
  let C := Called env p (abi K.sve) V "double" entry
  have task {g x} (k : C g x) : g.args = [a g, n g] ∧ double K.limbs (a g) (n g) = some x.2 := by
    have := k.task
    obtain ⟨_, _, _, l⟩ := g
    rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;> first | exact ⟨rfl, this⟩ | cases this
  have facts {g x} (k : C g x) : 1 ≤ n g ∧ n g < 2 ^ 16 ∧ a g + 16 ≤ 668 ∧ (∀ i, 36 ≤ i → i < 186 → i ∈ x.2.written) ∧ ∀ k < K.limbs, ∀ j < 16, 192 + 680 * k + (a g + j) ∈ x.2.written := by
    obtain ⟨b, e⟩ := Option.ite_none_right_eq_some.1 (task k).2
    cases e' : x.2; rw [e'] at e; cases e
    refine ⟨b.1, b.2.1, b.2.2, fun i u v => List.mem_append_left _ (List.mem_append_left _ (spills_mem u v)), fun k hk j hj => ?_⟩
    by_cases q : 4 ≤ j ∧ j < 8
    · refine List.mem_append_right _ (List.append_nil (chained ..) ▸ chained_mem (cl := 17) (List.mem_map_of_mem ?_) hk)
      obtain ⟨q1, q2⟩ := q
      interval_cases j <;> simp
    · refine List.mem_append_left _ (List.mem_append_right _ (lost_mem (List.mem_map_of_mem ?_) hk))
      interval_cases j <;> simp at q ⊢
  have sz : 190 + 680 * K.limbs ≤ V.size := by simp only [hV, vector]; omega
  -- what is known with r turns to go
  let Left (g : Shown) (x : State × Task) (s : State) (r : ℕ) := ∀ q : Plane (ZMod m), q.e = q.w - q.t → Has V (K.seg 0 default) (z g) x.1 (planeAt q) →
    ∃ u : Plane (ZMod m), u.e = u.w - u.t ∧ (ring m).doubles (n g) q = (ring m).doubles r u ∧ Has V (K.seg 0 default) (z g) s (planeAt u)
  let In (g : Shown) (x : State × Task) (s : State) (r at' : ℕ) := C g x ∧ Mid env p K.sve V g x s ∧ s.rip = env.sym (.code at') ∧ word s.mem g.w 180 = g.w + .ofNat 64 (8 * (192 + a g)) + 0 ∧ Left g x s r
  have flatSees {S : Seg} {g x st i} (k : C g x) (w : S.wins = []) (f : S.flats.all fun r => 36 ≤ r.1 && r.2.1 ≤ 186) (v : S.Sees (z g).o st i) : i ∈ x.2.written := by
    rcases v with ⟨r, hr, -, u, v⟩ | ⟨v, hv, -⟩
    · have := List.all_eq_true.1 f r hr; simp at this; exact (facts k).2.2.2.1 i (by omega) (by omega)
    · rw [w] at hv; cases hv
  have flatFits {S : Seg} (g) (e : S.stride = 680 ∧ S.limbs = K.limbs) (w : S.wins = []) (f : S.flats.all fun r => r.2.1 ≤ 190 && r.1 < r.2.1) : S.Fits (z g).o 190 V.size :=
    ⟨by rw [e.1, e.2]; exact sz, fun r hr => by simpa using List.all_eq_true.1 f r hr, w ▸ nofun, w ▸ nofun⟩
  have same {S : Seg} {g x s s' r} (k : C g x) (d : Mid env p K.sve V g x s) (f : S.Fits (z g).o 190 V.size) (A : S.After env (meaning table) (z g) s s') (w : S.wins = []) (l : Left g x s r) : Left g x s' r := fun q e b => by
    obtain ⟨u, u1, u2, u3⟩ := l q e b
    refine ⟨u, u1, u2, fun y hy => ?_⟩
    have := u3 y hy
    have b := (facts k).2.2.1
    rwa [show ((K.seg 0 default).places y.1).map ((z g).get s') = ((K.seg 0 default).places y.1).map ((z g).get s) from ?_]
    simp only [planeAt, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp only [Seg.places, List.map_map] <;> refine List.map_congr_left fun j hj => word_spared (z := z g) d.ok f A ?_ ?_
    all_goals have : j < K.limbs := List.mem_range.1 hj
    all_goals first | (show 192 + a g + (680 * j + _) < V.size; omega) | (rintro (⟨r, hr, -, -, v⟩ | ⟨v, hv, -⟩); (have := f.2.1 r hr; change 192 + a g + _ < _ at v; omega); rw [w] at hv; cases hv)
  have wins (i) (hi : i < 2) (v) (hv : v ∈ (K.doubleRound turn backs i).wins) : v.b = 0 ∧ v.lo < v.hi ∧ v.hi ≤ 16 := by
    have : (K.doubleRound turn backs i).wins.all fun v => v.b == 0 && v.lo < v.hi && v.hi ≤ 16 := by interval_cases i <;> rfl
    simpa [and_assoc] using List.all_eq_true.1 this v hv
  have roundFits (g x i) (k : C g x) (hi : i < 2) : (K.doubleRound turn backs i).Fits (z g).o 190 V.size := by
    have := (facts k).2.2.1
    refine ⟨sz, fun r hr => aside_fits hr (by split <;> decide), fun v hv => ?_, fun v hv _ v' hv' e => absurd ((wins i hi v hv).1.trans (wins i hi v' hv').1.symm) e⟩
    have := wins i hi v hv
    show 190 ≤ 192 + a g + _ ∧ 192 + a g + _ ≤ 190 + 680 ∧ _; omega
  have roundSees {g x i st j} (k : C g x) (hi : i < 2) (v : (K.doubleRound turn backs i).Sees (z g).o st j) : j ∈ x.2.written ∨ st = false ∧ j = 186 := by
    obtain ⟨-, -, -, f1, f2⟩ := facts k
    rcases v with ⟨r, hr, w, u, v⟩ | ⟨v, hv, -, k, hk, u, w⟩
    · exact (aside_sees hr (by split <;> decide) w u v).imp_left fun c => f1 j c.1 c.2
    · have := wins i hi v hv
      change 192 + a g + 680 * k + _ ≤ _ at u; change _ < 192 + a g + 680 * k + _ at w
      have := f2 k hk (j - (192 + a g + 680 * k)) (by omega)
      exact .inl (by rwa [show 192 + 680 * k + (a g + (j - (192 + a g + 680 * k))) = j by omega] at this)
  have near {x : State × Task} {st j} (v : j ∈ x.2.written ∨ st = false ∧ j = 186) : x.2.Near j ∨ st = false ∧ j = 186 := v.imp_left .inl
  have wr {g x i j} (k : C g x) (hi : i < 2) (v : (K.doubleRound turn backs i).Sees (z g).o true j) : j ∈ x.2.written := (roundSees k hi v).resolve_right (by simp)
  have Mi (f i) (hi : i < 26) (e : f = K.fns + i) : Maps V m ((meaning table).fn f) (classes (f - K.fns)) 17 (formula (f - K.fns)) := by rw [e, Nat.add_sub_cancel_left]; exact M i hi
  -- a turn, for parameters that come from any g
  have body {ι} (π : ι → Shown) (r : ι → ℕ) : Walk env (fun g => Seen env p (abi K.sve) (π g)) (fun g x s => In (π g) x s (r g + 1) turn ∧ s.reg (A64.xLoc 7) = .ofNat 64 (r g + 1))
      fun g x s => In (π g) x s (r g) (backs.getD 1 0) ∧ word s.mem (π g).w 183 = .ofNat 64 (r g + 1) := by
    let Half (g : ι) (x : State × Task) (s : State) := C (π g) x ∧ Mid env p K.sve V (π g) x s ∧ s.rip = env.sym (.code (backs.getD 0 0)) ∧ word s.mem (π g).w 180 = (π g).w + .ofNat 64 (8 * (192 + a (π g))) + 0 ∧
      word s.mem (π g).w 183 = .ofNat 64 (r g + 1) ∧ ∀ q : Plane (ZMod m), q.e = q.w - q.t → Has V (K.seg 0 default) (z (π g)) x.1 (planeAt q) →
        ∃ u : Plane (ZMod m), u.e = u.w - u.t ∧ (ring m).doubles (n (π g)) q = (ring m).doubles (r g + 1) u ∧
          Has V (K.seg 0 default) (z (π g)) s (next (K.doubleRound turn backs 0) (fun _ => 17) (fun f => formula (f - K.fns)) (planeAt u))
    refine Walk.trans (Q := Half) (h2.walk hl hF (fun g => z (π g)) (fun _ => []) 190 ?_ ?_) (h3.walk hl hF (fun g => z (π g)) (fun _ => []) 190 ?_ ?_)
    · rintro g x s ⟨⟨k, d, rip, pk, -⟩, -⟩
      refine ⟨⟨d.ok, d.aligned, rfl, Nat.le_add_left 1 _⟩, roundFits _ _ 0 k (by decide), rip, ?_, rfl, nofun, fun e h => touches h fun _ _ v => near (roundSees k (by decide) v)⟩
      simp only [Kind.doubleRound, List.forall_mem_cons]; exact ⟨d.space.trans (BitVec.add_zero _).symm, pk, d.flag, nofun⟩
    · rintro g x s s' ⟨⟨k, d, rip, pk, l⟩, cnt⟩ A
      have f := roundFits _ _ 0 k (by decide)
      refine ⟨k, d.next f A rfl (fun _ h => h) (.head _) rfl fun _ => wr k (by decide), A.rip, (flat_spared (z := z _) d.ok f A (by decide) rfl).trans pk,
        (A.left (word1 183, .inp 0) (.tail _ (.head _))).trans cnt, fun q e b => (l q e b).imp fun u hu => ⟨hu.1, hu.2.1, ?_⟩⟩
      refine Has.next (S := K.doubleRound turn backs 0) (cls := fun f => classes (f - K.fns)) hu.2.2 d.ok f A rfl ?_ ?_ <;>
        simp only [Kind.doubleRound, Kind.products, Kind.doubling, List.getD_cons_zero, List.zipIdx, List.map, List.forall_mem_cons]
      · exact ⟨Mi _ 0 (by decide) rfl, Mi _ 1 (by decide) rfl, Mi _ 2 (by decide) rfl, Mi _ 3 (by decide) rfl, nofun⟩
      · simp only [Nat.add_assoc, Nat.add_sub_cancel_left]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩
    · rintro g x s ⟨k, d, rip, pk, -⟩
      refine ⟨⟨d.ok, d.aligned, rfl, Nat.le_add_left 1 _⟩, roundFits _ _ 1 k (by decide), rip, ?_, rfl, nofun, fun e h => touches h fun _ _ v => near (roundSees k (by decide) v)⟩
      simp only [Kind.doubleRound, List.forall_mem_cons]; exact ⟨d.space.trans (BitVec.add_zero _).symm, pk, d.flag, nofun⟩
    · rintro g x s s' ⟨k, d, rip, pk, cnt, l⟩ A
      have f := roundFits _ _ 1 k (by decide)
      refine ⟨⟨k, d.next f A rfl (fun _ h => h) (.head _) rfl fun _ => wr k (by decide), A.rip, (flat_spared (z := z _) d.ok f A (by decide) rfl).trans pk, fun q e b => ?_⟩,
        (flat_spared (z := z _) d.ok f A (by decide) rfl).trans cnt⟩
      obtain ⟨u, u1, u2, u3⟩ := l q e b
      have := Has.next (S := K.doubleRound turn backs 1) (out := fun _ => 17) (g := fun f => formula (f - K.fns)) (cls := fun f => classes (f - K.fns)) u3 d.ok f A rfl
        (by simp only [Kind.doubleRound, Kind.products, Kind.doubling, List.getD_cons_succ, List.getD_cons_zero, List.zipIdx, List.map, List.forall_mem_cons]
            exact ⟨Mi _ 4 (by decide) rfl, Mi _ 5 (by decide) rfl, Mi _ 6 (by decide) rfl, Mi _ 7 (by decide) rfl, nofun⟩)
        (by simp only [Kind.doubleRound, Kind.products, Kind.doubling, List.getD_cons_succ, List.getD_cons_zero, List.zipIdx, List.map, List.forall_mem_cons, Nat.add_assoc, Nat.add_sub_cancel_left]
            exact ⟨rfl, rfl, rfl, rfl, nofun⟩)
      exact ⟨(ring m).double u, rfl, u2, fun y hy => this y (double_next u u1 y hy)⟩
  refine performs_of rfl lab ((head hl hF h0 sz (fun g x k => by rw [(task k).1]; rfl) ⟨rfl, rfl, rfl, rfl⟩).trans (Walk.trans (Q := fun g x s => In g x s (n g - 0) turn ∧ s.reg (A64.xLoc 7) = .ofNat 64 (n g - 0))
    (h1.walk hl hF z (fun _ => []) 190 ?_ ?_) (Walk.trans (Walk.loop (I := fun t g x s => In g x s (n g - t) turn ∧ s.reg (A64.xLoc 7) = .ofNat 64 (n g - t)) (fun g => n g - 1)
      (Walk.trans (Q := fun g x s => g.2 < n g.1 - 1 ∧ In g.1 x s (n g.1 - g.2 - 1) (backs.getD 1 0) ∧ word s.mem g.1.w 183 = .ofNat 64 (n g.1 - g.2 - 1 + 1)) ?_ (h4.walk hl hF (fun g => z g.1) (fun g => [.ofNat 64 (n g.1 - g.2)]) 190 ?_ ?_)))
      (((body (fun g => g) fun _ => 0).mono ?_ fun _ _ _ k => k).trans (h5.walk hl hF z (fun g => [.ofNat 64 1, g.lr]) 190 ?_ ?_)))))
  · rintro g x s ⟨k, d, rip, o, -⟩
    rw [(task k).1] at o
    simp only [List.map, doubleHead_eval, List.cons.injEq] at o
    refine ⟨⟨d.ok, d.aligned, rfl, Nat.le_add_left 1 _⟩, flatFits g ⟨rfl, rfl⟩ rfl rfl, rip, ?_, rfl, nofun, fun e h => touches h fun _ _ v => .inl (.inl (flatSees k rfl rfl v))⟩
    simp only [Kind.park, List.forall_mem_cons]
    exact ⟨d.space.trans (BitVec.add_zero _).symm, o.2.1, nofun⟩
  · rintro g x s s' ⟨k, d, rip, o, e⟩ A
    have f : (K.park turn).Fits (z g).o 190 V.size := flatFits g ⟨rfl, rfl⟩ rfl rfl
    rw [(task k).1] at o
    simp only [List.map, doubleHead_eval, List.cons.injEq] at o
    refine ⟨⟨k, d.next f A rfl (fun _ h => .tail _ h) (.head _) rfl fun _ => flatSees k rfl rfl, A.rip, A.left _ (.tail _ (.head _)), same k d f A rfl fun q b u => ⟨q, b, rfl, fun y hy => ?_⟩⟩, (A.kept _ (.head _)).trans o.2.2.1⟩
    have b := (facts k).2.2.1
    rw [show ((K.seg 0 default).places y.1).map ((z g).get s) = ((K.seg 0 default).places y.1).map ((z g).get x.1) from ?_]; exact u y hy
    simp only [planeAt, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp only [Seg.places, List.map_map] <;> refine List.map_congr_left fun j hj => e _ ?_
    all_goals have : j < K.limbs := List.mem_range.1 hj
    all_goals show 192 + a g + (680 * j + _) < V.size; omega
  · obtain ⟨T, b⟩ := body (ι := Shown × ℕ) (·.1) fun g => n g.1 - g.2 - 1
    exact ⟨T, fun g x s u k => (b g x s u (by have := k.1; beta_reduce; rw [show n g.1 - g.2 - 1 + 1 = n g.1 - g.2 by omega]; exact k.2)).imp fun _ h => h.imp fun _ h => ⟨h.1, ⟨k.1, h.2.1⟩, h.2.2⟩⟩
  · rintro g x s ⟨t, ⟨k, d, rip, -⟩, cnt⟩
    have := facts k
    refine ⟨⟨d.ok, d.aligned, rfl, Nat.le_add_left 1 _⟩, flatFits g.1 ⟨rfl, rfl⟩ rfl rfl, rip, ?_, congrArg ([·]) (cnt.trans (by congr 1; omega)), ?_, fun e h => touches h fun _ _ v => .inl (.inl (flatSees k rfl rfl v))⟩
    · rintro _ (_ | ⟨_, ⟨⟩⟩); exact d.space.trans (BitVec.add_zero _).symm
    · rw [show (K.doubleAgain turn backs).control = Kind.more from rfl, more_eval (by omega) (by omega)]; rintro _ (_ | ⟨_, ⟨⟩⟩); decide
  · rintro g x s s' ⟨t, ⟨k, d, rip, pk, l⟩, cnt⟩ A
    have := facts k
    have f : (K.doubleAgain turn backs).Fits (z g.1).o 190 V.size := flatFits g.1 ⟨rfl, rfl⟩ rfl rfl
    have o : [s'.reg (A64.xLoc 7)] = ((total Kind.more).fn 0 [word s.mem g.1.w 183]).take 1 := A.outs
    rw [cnt, more_eval (by omega) (by omega)] at o
    exact ⟨⟨k, d.next f A rfl (fun _ h => h) (.head _) rfl fun _ => flatSees k rfl rfl, A.rip, (flat_spared (z := z _) d.ok f A (by decide) rfl).trans pk, same k d f A rfl l⟩, (List.cons.inj o).1⟩
  · rintro g x s k
    have := facts k.1.1
    rwa [show n g - (n g - 1) = 0 + 1 by omega] at k
  · rintro g x s ⟨⟨k, d, rip, -⟩, cnt⟩
    refine ⟨⟨d.ok, d.aligned, rfl, Nat.le_add_left 1 _⟩, flatFits g ⟨rfl, rfl⟩ rfl rfl, rip, ?_, congrArg₂ ([·, ·]) cnt d.lr, ?_, fun e h => touches h fun _ _ v => .inl (.inl (flatSees k rfl rfl v))⟩
    · rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩); exacts [d.space.trans (BitVec.add_zero _).symm, d.sp]
    · rw [show (K.back _ _ _ Kind.done).control = Kind.done from rfl, done_eval]; rintro _ (_ | ⟨_, ⟨⟩⟩); decide
  · rintro g x s s' ⟨⟨k, d, rip, pk, l⟩, cnt⟩ A
    have f : (K.back (backs.getD 1 0) [word1 183] [false] Kind.done).Fits (z g).o 190 V.size := flatFits g ⟨rfl, rfl⟩ rfl rfl
    obtain ⟨b1, b2⟩ := d.back ⟨k.sp, k.lr⟩ A (fun _ => flatSees k rfl rfl) ⟨rfl, rfl, ⟨_, _, rfl⟩, fun _ h => h⟩
    refine ⟨b1, fun known t ht ν src _ y hy => ?_, b2⟩
    rw [(task k).1] at ht
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 (show double K.limbs (a g) (n g) = some t from ht)
    cases e
    have pe (s : State) (j cl) := places_el (S := K.seg 0 default) (z := z g) (s := s) (b := 0) (j := j) (i := a g + j) (cl := cl) rfl (Nat.add_assoc ..)
    let e (j) := el K.limbs (a g + j) 17
    obtain ⟨u, -, u2, u3⟩ := same k d f A rfl l ((ring m).plane (ν (e 4)) (ν (e 5)) (ν (e 6)) (ν (e 7))) rfl (by
      simp only [Has, planeAt, List.forall_mem_cons, pe _ _ 17, Ops.plane, ring, sub_add_cancel]
      refine ⟨src (e 4) ?_, src (e 5) ?_, src (e 6) ?_, src (e 7) ?_, nofun⟩ <;> simp [chained, Elem.srcs, e])
    simp only [Has, planeAt, List.forall_mem_cons, pe _ _ 17] at u3
    simp only [chained, List.map, List.zipIdx, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp only [Elem.value, Chain.run, List.map, List.getD_cons_zero, List.getD_cons_succ] <;> rw [u2]
    exacts [u3.1, u3.2.1, u3.2.2.1, u3.2.2.2.1]

end NistP.GoSmall.Asm.Arm
