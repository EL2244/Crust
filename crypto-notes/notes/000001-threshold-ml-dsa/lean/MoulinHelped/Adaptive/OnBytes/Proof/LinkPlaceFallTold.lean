import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceFallLoop
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceEasy
/-! # What the vault of the reduction states at a fall -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Common.Hop (leaves_bind leaves_map leaves_true)
variable {G : Setup} {W : Watch G} {z : Stand G} {s : HiddenStore G} {P : List (Party G)} {links : List (Link G)} {h : Party G}

theorem mem_toldPts {l : Link G} {i j a c p} : p ∈ (l.told i j a).flatMap (·.points c) ↔ ∃ u h w, (l.streamId i j u h).input = some w ∧
    p = ((2, c, label w.1, encode w.2), .draws (modulus h) (halfOf h (a u)), 0) := by
  simp only [Link.told, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨f, ⟨u, -, rfl | rfl⟩, m⟩ <;> obtain ⟨w, m₀, rfl⟩ := List.mem_map.1 m
    exacts [⟨u, false, w, by simpa using m₀, rfl⟩, ⟨u, true, w, by simpa using m₀, rfl⟩]
  · rintro ⟨u, h, w, q, rfl⟩
    cases h
    exacts [⟨_, ⟨u, by simp [uses], .inl rfl⟩, List.mem_map.2 ⟨w, by simp [q], rfl⟩⟩, ⟨_, ⟨u, by simp [uses], .inr rfl⟩, List.mem_map.2 ⟨w, by simp [q], rfl⟩⟩]
/-- The points that the vault states, with their values, from what the places showed. -/
def told (s : HiddenStore G) (F : Finset (Party G)) (links : List (Link G)) (Y : List (Party G × Held G)) : List (Place × Stated × ℕ) :=
  let set := links.map (·.fixes F Y); s.stated (set.flatMap (·.1)) (set.flatMap (·.2))
/-- The link with the task of its session. -/
def back (l : Link G) (I : SessionId G) : Link G := { l with task := I.1 }
def fixesAt (F : Finset (Party G)) (Y : List (Party G × Held G)) (l : Link G) (I : SessionId G) : List (ℕ × Disclosure) × List Pad :=
  ((((back l I).rows I F Y).filter (·.1 ∈ I.1.partners l.party)).flatMap (fun x =>
      ((back l I).told l.party x.1 x.2.1 ++ (back l I).told x.1 l.party x.2.2).map (l.runs x.1, ·)) ++ (Y.lookup l.party).elim [] fun y =>
      (if l.ditherSalt = [] then [] else l.seeds.zipIdx.map fun x => (x.1, .dither ((back l I).dither x.2) I.1.roundingRow (y.dither l.first x.2))) ++
      (l.wide.bind fun x => l.runBelow.getRight?.map fun e => (x, .wide (y.wide e))).toList,
    ((back l I).rows I F Y).flatMap fun x => (back l I).padsAt l.sid x.1 l.party x.1 x.2.1 false ++ (back l I).padsAt l.sid x.1 x.1 l.party x.2.2 false ++
      if l.ctx = [] then [] else (back l I).padsAt l.ctx x.1 (min l.party x.1) (max l.party x.1) (if l.party < x.1 then x.2.1 else x.2.2) true)
theorem fixes_eq (F Y) (l : Link G) : l.fixes F Y = l.rid.elim ([], []) (fixesAt F Y l) := rfl
/-- What link l of session I states. -/
def Says (s : HiddenStore G) (F : Finset (Party G)) (Y : List (Party G × Held G)) (l : Link G) (I : SessionId G) (p : Place × Stated × ℕ) : Prop :=
  (∃ o A, (o, A) ∈ (back l I).rows I F Y ∧ ∃ a b B u h x, (a = l.party ∧ b = o ∧ B = A.1 ∨ a = o ∧ b = l.party ∧ B = A.2) ∧
    pt s (back l I) o a b u h = some x ∧ p = (x, .draws (modulus h) (halfOf h (B u)), 0)) ∨
  ∃ y, Y.lookup l.party = some y ∧ ((l.ditherSalt ≠ [] ∧ ∃ n x c : ℕ, l.seeds[n]? = some x ∧ s.names[x]? = some (.inl c) ∧
      p ∈ (Disclosure.dither ((back l I).dither n) I.1.roundingRow (y.dither l.first n)).points c) ∨
    ∃ x e c : ℕ, l.wide = some x ∧ l.runBelow = .inr e ∧ s.names[x]? = some (.inl c) ∧ p ∈ (Disclosure.wide (y.wide e)).points c)
theorem left_getD {m : List (ℕ ⊕ Bytes)} {n c : ℕ} : (m.getD n (.inr [])).getLeft? = some c ↔ m[n]? = some (.inl c) := by
  rw [List.getD_eq_getElem?_getD]
  rcases m[n]? with _ | _ | _ <;> simp
theorem mem_statedAt {set pads p} : p ∈ s.stated set pads ↔ (∃ x ∈ set, ∃ c, s.names[x.1]? = some (.inl c) ∧ p ∈ x.2.points c) ∨
    ∃ x ∈ pads.filter (!·.2.2.2.2), ∃ c, s.pairs[x.1]? = some (.inl c) ∧
      p = ((1, c, label "pad", encode (x.2.1 ++ [le 8 (modulus x.2.2.1)])), .draws (modulus x.2.2.1) x.2.2.2.1, 0) := by
  simp only [HiddenStore.stated, List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList, Option.mem_def, left_getD]
  refine or_congr (exists_congr fun x => and_congr_right fun _ => ?_) (exists_congr fun x => and_congr_right fun _ => by simp only [eq_comm])
  simp only [← left_getD]
  cases (s.names.getD x.1 (.inr [])).getLeft? <;> simp
theorem mem_fixes {F Y} {l : Link G} {I p} (h : l.rid = some I) :
    ((∃ x ∈ (l.fixes F Y).1, ∃ c, s.names[x.1]? = some (.inl c) ∧ p ∈ x.2.points c) ∨ ∃ x ∈ (l.fixes F Y).2.filter (!·.2.2.2.2), ∃ c, s.pairs[x.1]? = some (.inl c) ∧
      p = ((1, c, label "pad", encode (x.2.1 ++ [le 8 (modulus x.2.2.1)])), .draws (modulus x.2.2.1) x.2.2.2.1, 0)) ↔ Says s F Y l I p := by
  rw [fixes_eq, h, Option.elim_some]
  have e1 : (back l I).party = l.party := rfl
  have e2 : (back l I).task = I.1 := rfl
  have e3 : (back l I).keys = l.keys ∧ (back l I).runs = l.runs ∧ (back l I).sid = l.sid := ⟨rfl, rfl, rfl⟩
  unfold Says fixesAt
  generalize back l I = l₀ at *
  constructor
  · rintro (⟨x, m, c, hc, mp⟩ | ⟨x, m, c, hc, rfl⟩)
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨⟨o, A, B⟩, m₁, m₂⟩ := List.mem_flatMap.1 m
        obtain ⟨m₁, pa⟩ := List.mem_filter.1 m₁
        obtain ⟨d, m₃, rfl⟩ := List.mem_map.1 m₂
        have pa : o ∈ l₀.task.partners l₀.party := by rw [e1, e2]; simpa using pa
        have one {a b C} (q : d ∈ l₀.told a b C) : ∃ u h x, pt s l₀ o a b u h = some x ∧ p = (x, .draws (modulus h) (halfOf h (C u)), 0) := by
          obtain ⟨u, f, w, i, rfl⟩ := mem_toldPts.1 (List.mem_flatMap.2 ⟨d, q, mp⟩)
          have ne : u ≠ .online := by rintro rfl; cases f <;> cases i
          exact ⟨u, f, _, by simp only at hc; simp [pt, ptOf, ne, runOf, pa, e3.2.1, hc, i], rfl⟩
        refine .inl ⟨o, (A, B), m₁, ?_⟩
        rcases List.mem_append.1 m₃ with q | q <;> obtain ⟨u, f, x, q₁, q₂⟩ := one q
        exacts [⟨_, _, _, u, f, x, .inl ⟨rfl, rfl, rfl⟩, q₁, q₂⟩, ⟨_, _, _, u, f, x, .inr ⟨rfl, rfl, rfl⟩, q₁, q₂⟩]
      · cases w : Y.lookup l.party with
        | none => rw [w] at m; cases m
        | some y =>
          rw [w] at m
          refine .inr ⟨y, rfl, ?_⟩
          rcases List.mem_append.1 m with m | m
          · split_ifs at m with q
            · cases m
            obtain ⟨⟨a, n⟩, m', rfl⟩ := List.mem_map.1 m
            exact .inl ⟨q, n, a, c, List.mem_zipIdx_iff_getElem?.1 m', hc, mp⟩
          · simp only [Option.mem_toList, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at m
            obtain ⟨a, q, e, q', rfl⟩ := m
            exact .inr ⟨a, e, c, q, Sum.getRight?_eq_some_iff.1 q', hc, mp⟩
    · obtain ⟨m, fl⟩ := List.mem_filter.1 m
      obtain ⟨⟨o, A, B⟩, m₁, m₂⟩ := List.mem_flatMap.1 m
      refine .inl ⟨o, (A, B), m₁, ?_⟩
      have m₂' : x ∈ l₀.padsAt l.sid o l.party o A false ++ l₀.padsAt l.sid o o l.party B false := by
        rcases List.mem_append.1 m₂ with q | q
        · exact q
        · exfalso
          by_cases h0 : l.ctx = []
          · simp [h0] at q
          · rw [if_neg h0] at q
            simp only [Link.padsAt, List.mem_cons, List.not_mem_nil, or_false] at q
            rcases q with rfl | rfl <;> simp at fl
      clear m₂
      have po : pairOf s l₀ o = some (.inl c) := by
        simp only [Link.padsAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m₂'
        rw [pairOf]; rcases m₂' with rfl | rfl | rfl | rfl <;> exact hc
      simp only [Link.padsAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m₂'
      rcases m₂' with rfl | rfl | rfl | rfl
      exacts [⟨_, _, _, .online, false, _, .inl ⟨rfl, rfl, rfl⟩, by simp [pt, ptOf, po, e2, e3], rfl⟩,
        ⟨_, _, _, .online, true, _, .inl ⟨rfl, rfl, rfl⟩, by simp [pt, ptOf, po, e2, e3], rfl⟩,
        ⟨_, _, _, .online, false, _, .inr ⟨rfl, rfl, rfl⟩, by simp [pt, ptOf, po, e2, e3], rfl⟩,
        ⟨_, _, _, .online, true, _, .inr ⟨rfl, rfl, rfl⟩, by simp [pt, ptOf, po, e2, e3], rfl⟩]
  · rintro (⟨o, ⟨A, A'⟩, m, a, b, B, u, f, x, d, w, rfl⟩ | ⟨y, w, ⟨q, n, x, c, m, hc, mp⟩ | ⟨x, e, c, q, q', hc, mp⟩⟩)
    · rcases pt_cases w with ⟨rfl, c, po, rfl⟩ | ⟨ne, c, v, ro, i, rfl⟩
      · refine .inr ⟨(l.keys o, [l.sid, I.1.part a, I.1.part b], f, halfOf f (B .online), false), List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨_, m, ?_⟩, rfl⟩, c, e3.1 ▸ po, by rw [e2, e3.2.2]⟩
        refine List.mem_append_left _ ?_
        rcases d with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases f <;> simp [Link.padsAt, e2, e3.1] <;> first | exact .inl rfl | exact .inr rfl
      · unfold runOf at ro; split_ifs at ro with pa
        obtain ⟨z, mz, mp⟩ := List.mem_flatMap.1 ((mem_toldPts (l := l₀) (a := B) (c := c)).2 ⟨u, f, v, i, rfl⟩)
        refine .inl ⟨(l.runs o, z), List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨m, by simpa [e1, e2] using pa⟩,
          List.mem_map.2 ⟨z, ?_, rfl⟩⟩), c, e3.2.1 ▸ ro, mp⟩
        rcases d with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        exacts [List.mem_append_left _ mz, List.mem_append_right _ mz]
    · refine .inl ⟨(x, _), List.mem_append_right _ ?_, c, hc, mp⟩
      rw [w]; refine List.mem_append_left _ ?_
      rw [if_neg q]; exact List.mem_map.2 ⟨(x, n), List.mem_zipIdx_iff_getElem?.2 m, rfl⟩
    · refine .inl ⟨(x, _), List.mem_append_right _ ?_, c, hc, mp⟩
      rw [w]; exact List.mem_append_right _ (by simp [q, q'])
theorem mem_told {F Y p} : p ∈ told s F links Y ↔ ∃ l ∈ links, ∃ I, l.rid = some I ∧ Says s F Y l I p := by
  simp only [told, mem_statedAt, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro (⟨x, ⟨_, ⟨l, m, rfl⟩, mx⟩, q⟩ | ⟨x, ⟨⟨_, ⟨l, m, rfl⟩, mx⟩, fl⟩, q⟩)
    · cases w : l.rid with
      | none => simp [fixes_eq, w] at mx
      | some I => exact ⟨l, m, I, w, (mem_fixes w).1 (.inl ⟨x, mx, q⟩)⟩
    · cases w : l.rid with
      | none => simp [fixes_eq, w] at mx
      | some I => exact ⟨l, m, I, w, (mem_fixes w).1 (.inr ⟨x, List.mem_filter.2 ⟨mx, fl⟩, q⟩)⟩
  · rintro ⟨l, m, I, w, q⟩
    rcases (mem_fixes w).2 q with ⟨x, mx, q⟩ | ⟨x, mx, q⟩
    · exact .inl ⟨x, ⟨_, ⟨l, m, rfl⟩, mx⟩, q⟩
    · obtain ⟨mx, fl⟩ := List.mem_filter.1 mx
      exact .inr ⟨x, ⟨⟨_, ⟨l, m, rfl⟩, mx⟩, fl⟩, q⟩
theorem mem_rows {l : Link G} {I F} {Y : List (Party G × Held G)} {o A} : (o, A) ∈ l.rows I F Y ↔ o ∈ others l ∧ Placed F l o ∧
    (((Y.lookup l.party).map fun y => (y.rows.lookup I).getD 0 o).or (((Y.lookup o).map fun y => (y.rows.lookup I).getD 0 l.party).map .swap)) = some A := by
  simp only [Link.rows, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff, Prod.mk.injEq, decide_eq_true_eq, Placed]
  exact ⟨fun ⟨_, ⟨a, b⟩, _, c, rfl, rfl⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨o, ⟨a, b⟩, A, c, rfl, rfl⟩⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Place
