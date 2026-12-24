import NistP.GoSmall.Seam.BytesSites
/-! # digits and touch -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

theorem cross_digits {x y z u m k f} (n0 : 0 < x) (tx : texts C.toParams F (.digits ⟨x, y, z, 0, 0⟩ m k) ≠ []) :
    Crosses h lanes (target arm b) ⟨"shape.digits", [.int (.ofNat x), .int (.ofNat y), .int (.ofNat z), .int (.ofNat x), .dat u, .int (.ofNat m), .int (.ofNat k)], f, x⟩ ⟨.digits ⟨x, y, z, 0, 0⟩ m k, [.words (.dat u)], [], 1, []⟩ := by
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ tx
  have act := texts_act (arm := arm) h _ j hj
  simp only [texts] at hj
  split at hj; swap; · cases hj
  rename_i lt
  obtain ⟨⟨g, sh⟩, hg, rfl⟩ := List.mem_map.1 hj
  replace hg := List.mem_filter.1 hg
  obtain ⟨hg, e⟩ := hg
  simp only [decide_eq_true_eq] at e
  obtain ⟨rfl, rfl⟩ := e
  have st := sited_digits arm F.name _ hg
  refine crosses_via (pkg_mem arm b) (text_prog arm .bits) (pkg_serving ..) (fun _ => s!"digits_{g}_{m}") none (p := ⟨[1], false, none, ""⟩) (fun _ => [eachAt f x 2, numberOf (.dat u)]) none (by both h <;> kernel_rfl)
    (fun _ _ => ⟨placed_runs (by simp [numberOf, eachAt]) (by simp [numberOf, eachAt, Given.data, Given.pointer]), by simp [numberOf, eachAt, Given.length]⟩) fun R Q sh known _ ι ν s _ _ _ =>
    ⟨(st.2 m lt).bound (k := ⟨_, _, _, _⟩) (g := [(0, eachAt f x 2), (1, numberOf (.dat u))]) (n := f + x) (by simp [hand, digitSite, give_number, st.1, eachAt, fixed, guard, T.unit, List.zipIdx_cons]) rfl rfl rfl rfl rfl rfl rfl,
      by simp [Sized, numberOf, eachAt, Given.bytes, Given.elements, Given.length], _, _, fun _ => Link.nine (value s.env (.dat u)).number, fun o => o 0, [], by simp [numberOf, eachAt],
      fun X _ _ => ⟨_, key_none _, rfl, .on act X, by matched'',
        fun z => by simp [fn, inputs, width, input_numberOf, List.zipIdx_cons], fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, eachAt, Given.runs, List.zipIdx_cons]⟩, fun _ => trivial,
      fun t _ o v r c => post_each (y := o 0) (fun _ => rfl) (by simpa [eachAt, Given.bytes] using c.length 0 _ rfl) (fun a => c.rest a nofun) (by simp [c.env, numberOf, eachAt, Given.named, List.zipIdx_cons])
        (by simpa [Rel.holds, In.read, flat_single] using r)⟩

theorem table_length {p d t len} (h : is F p lanes d t) (hs : t.head? = some 0) (hl : t[1]? = some len) : d.asTable.length = len := by
  match d, t with
  | .num _, [_] | .table _, [_] | .other _, [_] | .bytes _, [_] => cases hl
  | .num _, _ :: _ :: _ => cases h.1
  | .bytes _, _ :: _ :: _ => cases h.1; cases hs
  | .other _, _ :: _ :: _ => cases hs; exact absurd h.2 (by decide)
  | .table _, _ :: _ :: _ => cases hl; exact h.2.1

theorem give_table {k t n r} : give false k (arr n 64) (cut 64) (.tab t 0 n :: r) = some (tableAt t 0, r) :=
  (if_pos (by simp [T.bytes, T.unit])).trans rfl

theorem cross_touch {t len n r e f} (hr : r.getLast? = some (.int (.ofNat e))) (sm : r.all Link.small) (dv : len % e = 0) (m : (e, r.length - 1, len / e) ∈ Planes.touches) (ls : r.length = n + 1) :
    Crosses h lanes (target arm b) ⟨"touch", .tab t 0 len :: .items n :: r, f, 1⟩ ⟨.touch e (r.length - 1) (len / e), .table t 0 len :: r.dropLast.map .word, [], 1, []⟩ := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 hr
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.dropLast_concat, Nat.add_right_cancel_iff] at *
  subst ls
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero dv
  obtain ⟨⟨p0, l0⟩, st⟩ := sited_touch arm F.name _ m
  simp only at p0 l0
  have e0 : 0 < e := Nat.pos_of_mul_pos_right p0
  rw [Nat.mul_div_cancel_left _ e0] at *
  have q0 : 0 < q := Nat.pos_of_mul_pos_left p0
  have pl : l.all (· matches .int _ | .const _ | .dat _) := List.all_eq_true.2 fun a ha => by have := List.all_eq_true.1 sm a (List.mem_append_left _ ha); cases a <;> simp_all [Link.small]
  have prog : ∃ v c, Planes.text = (pkg arm).program v c := by cases arm; exacts [⟨_, _, rfl⟩, ⟨_, _, Planes.arm.symm⟩]
  refine crosses_via (pkg_mem arm b) prog (pkg_serving ..) (fun _ => s!"touch_{e}_{l.length}_{q}") none (p := { result := "dat" }) (fun _ => [tableAt t 0, itemsAt l 2]) (some f) (by both h <;> kernel_rfl)
    (fun _ _ => ⟨placed_runs (by simp [tableAt, itemsAt]) (by simp [tableAt, itemsAt, Given.data, Given.pointer]), by simp [tableAt, itemsAt, Given.length]⟩) fun R Q sh known _ ι ν s x y pre => ?_
  obtain ⟨K, p, nd⟩ := before_data (by decide) one_pos x y
  have tl : (s.env t).asTable.length = e * q := by
    simp only [List.map_cons, asks] at p
    exact table_length (K t (.inr ⟨_, _, .head _⟩)) p.1 (nd (by decide) t 0 _ (.head _))
  refine ⟨st.bound (k := ⟨_, _, _, _⟩) (g := [(0, tableAt t 0), (1, itemsAt l 2)]) (n := f) (by simp [hand, touchSite, give_table, give_items (.inr rfl) l0 pl, fixed, List.zipIdx_cons]) rfl rfl rfl rfl rfl rfl rfl,
    by simp [Sized, tableAt, itemsAt, Given.bytes, Given.elements, Given.length, Nat.mul_comm], _, _, fun _ => (s.env t).asTable ++ l.map fun x => .ofNat 64 ((value s.env x).number % 256 ^ 2), fun _ => [], [], by simp [tableAt, itemsAt],
    fun X _ _ => ⟨_, key_none _, rfl, .on (Tie.touch _ _ _ m) X, by simp +contextual [Match, One, Two, Planes.touchSum, tableAt, itemsAt, Given.pointer, Given.data, Given.bytes, Given.elements, tl, e0, q0, l0, List.zipIdx_cons, -Prod.forall] <;> try omega,
      fun z => by simp [Planes.touchSum, inputs, width, input_table, input_items, ← tl, List.zipIdx_cons], fun o => by simp [Planes.touchSum, outputs, List.zipIdx_cons], by simp [Planes.touchSum, changed, List.zipIdx_cons]⟩, fun _ => ?_,
    fun u _ o v _ c => post_one (y := [v]) rfl (fun a => c.rest a nofun) (by simp [c.env, tableAt, itemsAt, Given.named, Rel.data, val, List.zipIdx_cons]) trivial⟩
  have := digits_pre (pre := (s.env t).asTable) (ds := l.map fun x => BitVec.ofNat 64 ((value s.env x).number % 256 ^ 2)) (n := q) fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    have := pre (.ofNat 64 (value s.env a).number) (by simp only [List.map_cons, List.drop_succ_cons, List.drop_zero, List.map_map, List.mem_flatten, List.mem_map]; exact ⟨_, ⟨a, ha, rfl⟩, .head _⟩)
    simp only [BitVec.toNat_ofNat] at this ⊢; omega
  rwa [tl, List.length_map] at this

end NistP.GoSmall.Seam
