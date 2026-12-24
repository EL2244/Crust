import NistP.GoSmall.Seam.Lagged
import NistP.GoSmall.Seam.Touch
import NistP.GoSmall.Seam.Entered
import NistP.GoSmall.Seam.Sane
/-! # Units can be served -/
namespace NistP.GoSmall.Seam
open Isa Words Classical

theorem run_once {e : Isa.Core.Env} {r} (stop : e.code r = none) : ∀ {n m u s a b x y}, Isa.Core.run e n u s = some (a, x) → Isa.Core.run e m u s = some (b, y) → a.rip = r → b.rip = r → a = b
  | 0, 0, _, _, _, _, _, _, p, q, _, _ => by cases p; cases q; rfl
  | 0, _ + 1, _, _, _, _, _, _, p, q, h, _ => by cases p; simp [Isa.Core.run, Isa.Core.step, h, stop] at q
  | _ + 1, 0, _, _, _, _, _, _, p, q, _, h => by cases q; simp [Isa.Core.run, Isa.Core.step, h, stop] at p
  | n + 1, m + 1, u, s, _, _, _, _, p, q, h, k => by
    simp only [Isa.Core.run] at p q
    split at p; · cases p
    rename_i e1; rw [e1] at q
    split at p; · cases p
    rename_i e2
    dsimp only at q
    split at q; · cases q
    rename_i e3
    cases p; cases q
    exact run_once stop e2 e3 h k

theorem Enter.unique {arm e p name args kept changed σ u own may may' a b} (E : Enter arm e p name args kept changed σ) (x : Returns arm e u own may σ a) (y : Returns arm e u own may' σ b) : a = b := by
  obtain ⟨⟨_, _, x, -⟩, x', -⟩ := x
  obtain ⟨⟨_, _, y, -⟩, y', -⟩ := y
  cases arm <;> exact run_once E.stops x y x'.1 y'.1

theorem mem_objects {ts args o} (h : o ∈ objects ts args) : ∃ e, ts[o.1]? = some (.ptr e) ∧ args[o.1]? = some (.ptr o.2.1) ∧ o.2.2 = size e := by
  obtain ⟨⟨⟨t, v⟩, i⟩, hm, e⟩ := List.mem_filterMap.1 h
  have := List.getElem?_zip_eq_some.1 (List.mem_zipIdx_iff_getElem?.1 hm)
  unfold object at e
  split at e <;> cases e
  rename_i q; cases q
  exact ⟨_, this.1, this.2, rfl⟩

theorem objects_ordered (ts args) : (objects ts args).Pairwise (·.1 < ·.1) := by
  refine List.pairwise_filterMap.2 (List.Pairwise.imp (R := fun x y => x.2 < y.2) (fun h a ha b hb => ?_) ?_)
  · unfold object at ha hb
    split at ha <;> split at hb <;> simp_all
    obtain rfl := ha; obtain rfl := hb; exact h
  · rw [← List.pairwise_map (f := Prod.snd), List.zipIdx_map_snd]; exact List.pairwise_lt_range' ..

def small : T → Bool
  | .ptr e => size e ≤ 2 ^ 40 | _ => true

theorem serves_met {code} (ok : sane code) : ∃ env, ∀ arm name (params : List T), (code.labels.lookup ("Lgo_" ++ String.toLower name)).isSome → params.length ≤ 2 ^ 8 → params.all small →
    ∃ Y : Option Bool → Edge.Outside, ∀ X : Edge.Outside, (∀ flag : Option Bool, X (key name none (flag.toList.map fun b => (params.length - 1, b.toNat))) = Y flag "") → Serves arm env code X name params := by
  obtain ⟨env, H⟩ := enter_met ok
  refine ⟨env, fun arm name params label few sm => ?_⟩
  obtain ⟨entry, label⟩ := Option.isSome_iff_exists.1 label
  let a (i : ℕ) := 2 ^ 50 + i * 2 ^ 41
  have one (flag : Option Bool) (args : List Edge.Val) (m : Edge.Mem) : ∃ o, ∀ ts, params = ts ++ flag.toList.map (fun _ => T.bool) → List.Forall₂ (Fits m) ts args →
      ∃ (σ : Isa.Core.State) (last : W), (∀ b ∈ flag, last.toNat % 256 = b.toNat) ∧
      Enter arm env code name (args.zipIdx.map (slot a) ++ flag.toList.map fun _ => last) (fun _ _ => False) (fun x n => ∃ o ∈ objects ts args, x = (0, a o.1) ∧ n = o.2.2) σ ∧
      (objects ts args).Pairwise (fun x y => Apart (0, a x.1) x.2.2 (0, a y.1) y.2.2) ∧
      (∀ o ∈ objects ts args, ∀ j < o.2.2, seen σ.mem (0, a o.1 + j) = held m (o.2.1.blk, o.2.1.off + j)) ∧
      ∀ may σ', Returns arm env (fun _ _ => 0) (fun x => ∃ o ∈ objects ts args, m.opened o.2.1.blk ∧ ∃ j < o.2.2, x = (0, a o.1 + j)) may σ σ' → o =
        some (Edge.Val.unset, (objects ts args).foldl (fun m o => if m.opened o.2.1.blk then m.write o.2.1 (back σ'.mem (a o.1) o.2.2) else m) m) := by
    by_cases c : ∃ ts, params = ts ++ flag.toList.map (fun _ => T.bool) ∧ List.Forall₂ (Fits m) ts args
    swap; · exact ⟨none, fun ts x y => absurd ⟨ts, x, y⟩ c⟩
    obtain ⟨ts, e, f⟩ := c
    have len := f.length_eq
    have lp := congrArg List.length e
    simp only [List.length_append, List.length_map] at lp
    have bound (o) (ho : o ∈ objects ts args) : o.1 < 2 ^ 8 ∧ o.2.2 ≤ 2 ^ 40 := by
      obtain ⟨t, x, -, z⟩ := mem_objects ho
      have := List.all_eq_true.1 sm _ (e ▸ List.mem_append_left _ (List.mem_of_getElem? x))
      have := (List.getElem?_eq_some_iff.1 x).1
      simp only [small, decide_eq_true_eq] at *
      omega
    obtain ⟨σ, high, E⟩ := H arm name entry label (args.zipIdx.map (slot a) ++ flag.toList.map fun _ => .ofNat 64 (flag.getD false).toNat)
      (fun x : ℕ => match args[(x - 2 ^ 50) / 2 ^ 41]? with | some (Edge.Val.ptr p) => ((held m (p.blk, p.off + (x - 2 ^ 50) % 2 ^ 41)).getD 0).toBitVec | _ => 0) (by simp; omega)
    have E := E (fun _ _ => False) (fun x n => ∃ o ∈ objects ts args, x = (0, a o.1) ∧ n = o.2.2) (by
      rintro _ _ (⟨⟨⟩⟩ | ⟨o, ho, rfl, rfl⟩)
      have := bound o ho
      exact ⟨rfl, by simp only [a]; omega, by simp only [a]; omega⟩)
    refine ⟨if h : ∃ σ', Returns arm env (fun _ _ => 0) (fun x => ∃ o ∈ objects ts args, m.opened o.2.1.blk ∧ ∃ j < o.2.2, x = (0, a o.1 + j)) (fun _ => True) σ σ' then
      some (.unset, (objects ts args).foldl (fun m o => if m.opened o.2.1.blk then m.write o.2.1 (back h.choose.mem (a o.1) o.2.2) else m) m) else none, fun ts' e' _ => ?_⟩
    obtain rfl : ts = ts' := List.append_cancel_right (e.symm.trans e')
    refine ⟨σ, _, fun b hb => by cases hb; cases b <;> rfl, E, (objects_ordered ts args).imp_of_mem fun x _ lt => ?_, fun o ho j hj => ?_, fun may σ' r => ?_⟩
    · have := bound _ x
      simp only [Apart, a]; omega
    · have := bound o ho
      obtain ⟨t, x, y, z⟩ := mem_objects ho
      have fit := (List.forall₂_iff_get.1 f).2 o.1 (List.getElem?_eq_some_iff.1 x).1 (List.getElem?_eq_some_iff.1 y).1
      rw [List.get_eq_getElem, List.get_eq_getElem, (List.getElem?_eq_some_iff.1 x).2, (List.getElem?_eq_some_iff.1 y).2] at fit
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (fit.2 j (z ▸ hj))
      rw [seen, if_pos ⟨rfl, by simp only [a]; omega⟩, high _ (by simp only [a]; omega) (by simp only [a]; omega), show (a o.1 + j - 2 ^ 50) / 2 ^ 41 = o.1 by simp only [a]; omega,
        show (a o.1 + j - 2 ^ 50) % 2 ^ 41 = j by simp only [a]; omega, y]
      simp only [hv, Option.getD_some]
    · rw [dif_pos ⟨σ', r.any⟩, E.unique (Exists.choose_spec ⟨σ', r.any⟩) r]
  choose Y hY using one
  refine ⟨fun flag _ => Y flag, fun X hX => ?_⟩
  intro ts flag args m e f _
  obtain ⟨σ, last, p, q, r, s, t⟩ := hY flag args m ts e f
  refine ⟨fun _ _ => 0, σ, a, last, p, q, r, s, fun σ' x => ?_⟩
  rw [← t _ σ' x, ← show _ = Y flag args m from congrFun (congrFun (hX flag) args) m]
  cases flag <;> simp [e]

def keys (P : Package) : List (String × String × List T × Option Bool) := (P.funcs.filter (·.body = .none)).flatMap fun d =>
  [none, some false, some true].map fun flag => (key d.name none (flag.toList.map fun b => ((d.params.map (·.2)).length - 1, b.toNat)), d.name, d.params.map (·.2), flag)

theorem serving_of {T : Target} {P : Package} (ok : ∀ p ∈ T.texts, sane p) (h : ∀ z ∈ keys P, (keys P).lookup z.1 = some z.2 ∧ z.2.2.1.length ≤ 2 ^ 8 ∧ z.2.2.1.all small) : ∃ X, Serving T P X := by
  have one (name : String) : ∃ env, ∀ params : List Words.T, ∃ Y : Option Bool → Edge.Outside, params.length ≤ 2 ^ 8 → params.all small → ∀ code ∈ T.texts.find? fun p => (p.labels.lookup ("Lgo_" ++ name.toLower)).isSome,
      ∀ X : Edge.Outside, (∀ flag : Option Bool, X (key name none (flag.toList.map fun b => (params.length - 1, b.toNat))) = Y flag "") → Serves T.arm env code X name params := by
    cases e : T.texts.find? fun p => (p.labels.lookup ("Lgo_" ++ name.toLower)).isSome with
    | none => exact ⟨⟨fun _ => none, fun _ => 0⟩, fun _ => ⟨fun _ _ _ _ => none, fun _ _ => nofun⟩⟩
    | some code =>
      obtain ⟨env, H⟩ := serves_met (ok code (List.mem_of_find?_eq_some e))
      refine ⟨env, fun params => ?_⟩
      by_cases c : params.length ≤ 2 ^ 8 ∧ params.all small
      · obtain ⟨Y, hY⟩ := H T.arm name params (by simpa using List.find?_some e) c.1 c.2
        exact ⟨Y, fun _ _ _ x => Option.some.inj x ▸ hY⟩
      · exact ⟨fun _ _ _ _ => none, fun a b => absurd ⟨a, b⟩ c⟩
  choose env Y H using one
  refine ⟨fun f => match (keys P).lookup f with | some z => Y z.1 z.2.1 z.2.2 "" | none => fun _ _ => none, env, fun d hd body code hc => ?_⟩
  have mem (flag : Option Bool) : (key d.name none (flag.toList.map fun b => ((d.params.map (·.2)).length - 1, b.toNat)), d.name, d.params.map (·.2), flag) ∈ keys P :=
    List.mem_flatMap.2 ⟨d, List.mem_filter.2 ⟨hd, by simpa using body⟩, List.mem_map.2 ⟨flag, by rcases flag with _ | _ | _ <;> simp, rfl⟩⟩
  exact H _ _ (h _ (mem none)).2.1 (h _ (mem none)).2.2 code hc _ fun flag => by simp only [(h _ (mem flag)).1]

/-- STATUS: the units that word code calls can be run in this way. -/
theorem serving_met (arm b) : ∀ P ∈ [Amd64.package, Arm64.package, Ifma.package, Avx2.package, Neon.package], ∃ X, Serving (target arm b) P X := fun P hP =>
  serving_of (texts_sane arm b) (by revert P; decide +kernel)

end NistP.GoSmall.Seam
