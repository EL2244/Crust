import MoulinBinary.JoinOpen
import MoulinBinary.JoinLen
/-! All strings of the game are bytes, and short enough. -/
namespace Threshold.Moulin.On
open Skel Lang Processor
variable {n k : Nat} {a b : Bytes}

/-- At most n bytes. -/
def Upto (n : Nat) (b : Bytes) : Prop := b.length ≤ n ∧ ∀ x ∈ b, x < 256
theorem Upto.mono (h : Upto n a) (e : n ≤ k) : Upto k a := ⟨Nat.le_trans h.1 e, h.2⟩
theorem Upto.nil : Upto n [] := ⟨Nat.zero_le _, nofun⟩
theorem Upto.append (h : Upto n a) (h' : Upto k b) : Upto (n + k) (a ++ b) :=
  ⟨by have := h.1; have := h'.1; rw [List.length_append]; omega, fun x hx => (List.mem_append.1 hx).elim (h.2 x) (h'.2 x)⟩
theorem Upto.cons {x : Nat} (hx : x < 256) (h : Upto n a) : Upto (1 + n) (x :: a) :=
  Upto.append (a := [x]) ⟨Nat.le_refl _, fun _ m => List.mem_singleton.1 m ▸ hx⟩ h
theorem Upto.nat {x : Octets} (h : x.length ≤ n) : Upto n x.nat :=
  ⟨by rwa [Octets.nat, List.length_map], fun v hv => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hv; exact y.isLt⟩
theorem Upto.zeros (h : k ≤ n) : Upto n (.replicate k 0) :=
  ⟨by rwa [List.length_replicate], fun x hx => by rw [List.eq_of_mem_replicate hx]; decide⟩
theorem Upto.flatten : ∀ {l : List Bytes}, (∀ y ∈ l, Upto n y) → Upto (l.length * n) l.flatten
  | [], _ => Upto.nil
  | y :: l, h => ((h y List.mem_cons_self).append (Upto.flatten fun z hz => h z (List.mem_cons_of_mem _ hz))).mono
      (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    r.length = l.length ∧ ∀ y ∈ r, ∃ a, f a = some y
  | [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨h3, h4⟩ := mapM_some h2
    exact ⟨congrArg (· + 1) h3, fun c hc => (List.mem_cons.1 hc).elim (fun q => ⟨a, q ▸ h1⟩) (h4 c)⟩

structure Short (w : World Store) : Prop where
  ek : ∀ p b, w.ek p = some b → Upto (2 ^ 20) b
  secret : ∀ p, Upto (2 ^ 20) (w.secret p)
  files : ∀ x ∈ w.files, Upto 6637 x.2.1 ∧ Upto (2 ^ 31) x.2.2
  procs : ∀ P ∈ w.procs, Upto (2 ^ 31) P.store.1 ∧ Upto (2 ^ 31) P.store.2
variable {W : Num → Com} {w : World Store}
theorem Short.comDescr (hW : ∀ d, (W d).Fit) (h : Short w) {d : Num} {r : Bytes} (e : w.comDescr W d = some r) : Upto (2 ^ 28) r := by
  obtain ⟨l, h1, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨h2, h3⟩ := mapM_some h1
  obtain ⟨f1, f2, f3, f4, -, f6, f7⟩ := hW d
  unfold Com.least at f3 f7
  have hd : Upto 12 (head W d) := by
    refine ⟨by simp [head], fun x hx => ?_⟩
    simp only [head, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨_, -, rfl⟩ | rfl | rfl | rfl | rfl <;> first | exact Nat.mod_lt _ (by decide) | omega
  refine (hd.append (Upto.flatten (n := 2 ^ 20) fun y hy => ?_)).mono ?_
  · obtain ⟨i, hi⟩ := h3 y hy; exact h.ek _ _ hi
  · rw [h2, List.length_range]; omega
theorem Short.input (hW : ∀ d, (W d).Fit) (h : Short w) {p : Id} (hp : Honest W p) {e other inp x}
    (hx : w.input W p e other inp = some x) : e ≠ .make ∧ Upto (2 ^ 30) x.1 ∧ Upto (2 ^ 31) x.2 := by
  have i : p.2 < 256 := by have := hp.1; have := (hW p.1).2.2.2.1; omega
  have file : ∀ {q q' : Id × Bytes × Bytes → Bool} {y}, ((w.files.filter q).find? q').map (·.2) = some y →
      Upto 6637 y.1 ∧ Upto (2 ^ 31) y.2 := fun e => by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
    exact h.files z (List.mem_filter.1 (List.mem_of_find?_eq_some hz)).1
  unfold World.input at hx
  cases e <;> simp only [reduceCtorEq] at hx
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact ⟨nofun, (Upto.cons i (h.comDescr hW hr)).mono (by omega), Upto.nil⟩
  · exact ⟨nofun, (file hx).1.mono (by omega), (file hx).2⟩
  · obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact ⟨nofun, ((file hy).1.append (h.comDescr hW hr)).mono (by omega), (file hy).2⟩
  · split at hx
    · cases hx
    · obtain ⟨r, hr, hx⟩ := Option.bind_eq_some_iff.1 hx
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hx
      exact ⟨nofun, ((Upto.cons i (h.comDescr hW hr)).append (h.comDescr hW hr')).mono (by omega), Upto.nil⟩

theorem Short.file (h : Short w) {p : Id} {other inp x} (hx : w.input W p .batch other inp = some x) : Upto 6637 x.1 ∧ Upto (2 ^ 31) x.2 := by
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact h.files z (List.mem_filter.1 (List.mem_of_find?_eq_some hz)).1

/-- What the join asks of the text of the entries. -/
structure Tidy (code : Entry → Lang.Proc) : Prop where
  head : ∀ e, (code e).head.wf = .ok () ∧ (∀ a ∈ (code e).head.params, a.w = .u8) ∧ ∀ a ∈ (code e).head.locals, a.size.getD 0 ≤ 2 ^ 20
  body : ∀ e, (∃ sc, (code e).body.wf (code e).head true [] [] = .ok sc) ∧ told (code e).body = true
variable {code : Entry → Lang.Proc} {O : Oracle} {e : Entry} {c d x y : Bytes}
/-- Commits and replies of a call on strings of at most k bytes (msg and priv: k'). -/
theorem Tidy.marks (h : Tidy code) {k' : Nat} (hk : 2 ^ 20 ≤ k ∧ k ≤ k' ∧ k' < 2 ^ 64) (ha : Upto k a) (hb : Upto k b) (hc : Upto k c)
    (hd : Upto k' d) (hx : Upto k' x) (hy : Upto k y) :
    (∀ s, Ev.commit s ∈ trace O (opened (code e)) [a, b, c, d, x, y] → Upto k s.1 ∧ Upto k s.2) ∧
    ∀ o ∈ replies (trace O (opened (code e)) [a, b, c, d, x, y]), Upto k' o.1 ∧ Upto k o.2 := by
  have cut := cut_trace (O := O) (ins := [a, b, c, d, x, y]) (h.body e).1 (h.body e).2
  have wd := words_trace (O := O) (ins := [a, b, c, d, x, y]) (h.head e).1 (h.head e).2.1 (h.body e).1 fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    have := ha.1; have := hb.1; have := hc.1; have := hd.1; have := hx.1; have := hy.1
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by first | exact ha.2 | exact hb.2 | exact hc.2 | exact hd.2 | exact hx.2 | exact hy.2⟩
  have sz : ∀ j, let m := ([a, b, c, d, x, y].map (·.length) ++ (code e).head.locals.map (·.size.getD 0)).getD j 0
      m ≤ k' ∧ (j ≠ 3 → j ≠ 4 → m ≤ k) := fun j => by
    have := ha.1; have := hb.1; have := hc.1; have := hd.1; have := hx.1; have := hy.1
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact ⟨by simp only [List.map, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]; omega,
        fun _ _ => by simp only [List.map, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]; omega⟩
    | j + 6 =>
      have : ((code e).head.locals.map (·.size.getD 0)).getD j 0 ≤ 2 ^ 20 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases m : (code e).head.locals[j]? with
        | none => exact Nat.zero_le _
        | some v => exact (h.head e).2.2 v (List.mem_of_getElem? m)
      simp only [List.map, List.cons_append, List.nil_append, List.getD_cons_succ]
      exact ⟨by omega, fun _ _ => by omega⟩
  refine ⟨fun s hs => ?_, fun o ho => ?_⟩
  · have m := mem_opened rfl hs
    obtain ⟨c1, c2⟩ := cut _ m
    exact ⟨⟨Nat.le_trans (Nat.le_of_eq c1) ha.1, (wd _ m).1⟩, Nat.le_trans (Nat.le_of_eq c2) hb.1, (wd _ m).2⟩
  · obtain ⟨v, hv, z⟩ := List.mem_filterMap.1 ho
    cases v <;> cases z
    have m := mem_opened rfl hv
    obtain ⟨⟨i, c1⟩, j, j3, j4, c2⟩ := cut _ m
    exact ⟨⟨Nat.le_trans c1 (sz i).1, (wd _ m).1⟩, Nat.le_trans c2 ((sz j).2 j3 j4), (wd _ m).2⟩

end Threshold.Moulin.On
