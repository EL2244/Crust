-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapCalmBase`.
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTerms
import MoulinHelped.Adaptive.Static.Proof.Fast.GapPlan
import MoulinHelped.Adaptive.Static.Proof.Simulation.Shape
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (Box)
variable {G : Setup} {g : Oracles} {w w' : World G} {s s' : State G} {ds : List (Due G)} {p : Entries G} {γ : Shift G} {b b' : Box G}
  {C : Crowd G} {a a' : OnlineRun G} {c n : ℕ} {j : Party G}

def crowdAt (w : World G) (n : ℕ) (D : Due G) : Crowd G :=
  ⟨n, w.of n, D.base.afterCommit, D.told, fun j => fill D.base.afterCommit.task j (D.key j) (D.raw j + w.committed[n]?.elim 0 (·.2 j))⟩
theorem crowds_at (w : World G) (ds : List (Due G)) (n : ℕ) : (w.crowds ds)[n]? = ds[n]?.map (crowdAt w n) := List.getElem?_mapIdx
theorem crowds_size (w : World G) (ds : List (Due G)) : (w.crowds ds).length = ds.length := List.length_mapIdx
theorem crowds_same (h : w'.committed = w.committed) (ds : List (Due G)) : w'.crowds ds = w.crowds ds := by
  unfold World.crowds World.of; rw [h]
theorem crowd_no (h : (w.crowds ds)[n]? = some C) : C.no = n := by
  rw [crowds_at] at h; obtain ⟨D, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
theorem crowd_get (h : C ∈ w.crowds ds) : (w.crowds ds)[C.no]? = some C := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h; rwa [crowd_no hn]
theorem crowd_same {C' : Crowd G} (h : (w.crowds ds)[C.no]? = some C) (h' : C' ∈ w.crowds ds) (e : C'.no = C.no) : C' = C :=
  Option.some.inj ((crowd_get h').symm.trans (e ▸ h))
theorem crowds_add (h : ds.length = w.committed.length) (I : SessionId G) (v : Party G → OutputShares) (D : Due G) :
    (w.with I v).crowds (ds ++ [D]) = w.crowds ds ++ [crowdAt (w.with I v) ds.length D] := by
  refine List.ext_getElem? fun n => ?_
  rcases Nat.lt_or_ge n ds.length with lt | ge
  · rw [crowds_at, List.getElem?_append_left lt, List.getElem?_append_left (by rwa [crowds_size]), crowds_at]
    congr 1; funext D'
    simp only [crowdAt, World.of, World.with, List.getElem?_append_left (h ▸ lt), List.take_append_of_le_length (h ▸ lt.le)]
  · rw [crowds_at, List.getElem?_append_right ge, List.getElem?_append_right (by rwa [crowds_size]), crowds_size,
      List.getElem?_singleton, List.getElem?_singleton]
    split_ifs with z
    · rw [show n = ds.length by omega]; rfl
    · rfl

theorem less_at (h : s.runs[c]? = some a) : (less s γ).runs[c]? = some (lower γ a) := by
  show (s.runs.map _)[c]? = _; rw [List.getElem?_map, h]; rfl
theorem less_none (h : s.runs[c]? = none) : (less s γ).runs[c]? = none := by
  show (s.runs.map _)[c]? = _; rw [List.getElem?_map, h]; rfl
theorem less_size : (less s γ).runs.length = s.runs.length := List.length_map _
theorem less_calls : ∀ (x : List Ask) (s : State G), (∀ key share, .store key share ∈ x → share (lower γ a).own.2 = share a.own.2) →
    x.foldl (State.did g (lower γ a)) (less s γ) = less (x.foldl (State.did g a) s) γ
  | [], _, _ => rfl
  | x :: y, s, h => by
    rw [List.foldl_cons, List.foldl_cons, ← less_calls y _ fun key share m => h key share (List.mem_cons_of_mem _ m)]
    congr 1
    cases x with
    | store key share => simp only [State.did, h key share (List.mem_cons_self ..)]; rfl
    | _ => rfl
theorem calls_side : ∀ (x : List Ask) (s : State G), (x.foldl (State.did g a) s).fast = s.fast
  | [], _ => rfl
  | x :: y, s => (calls_side y _).trans (by cases x <;> rfl)

structure Grows (s s' : State G) : Prop where
  runs : ∀ x ∈ s.runs, ∃ y ∈ s'.runs, y.party = x.party ∧ y.own.1 = x.own.1
  armed : ∀ no j, Armed s' no j ↔ Armed s no j
  side : s'.fast.marks = s.fast.marks ∧ s'.fast.extra = s.fast.extra
theorem Grows.refl (s : State G) : Grows s s := ⟨fun x h => ⟨x, h, rfl, rfl⟩, fun _ _ => .rfl, rfl, rfl⟩
theorem Grows.trans {s'' : State G} (h : Grows s s') (h' : Grows s' s'') : Grows s s'' :=
  ⟨fun x hx => let ⟨y, hy, e, e'⟩ := h.runs x hx; let ⟨z, hz, f, f'⟩ := h'.runs y hy; ⟨z, hz, f.trans e, f'.trans e'⟩,
    fun no j => (h'.armed no j).trans (h.armed no j), h'.side.1.trans h.side.1, h'.side.2.trans h.side.2⟩
theorem mem_set_of (h : s.runs[c]? = some a) {x : OnlineRun G} (hx : x ∈ s.runs) : x = a ∨ x ∈ s.runs.set c a' := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  by_cases e : c = n
  · subst e; exact .inl (Option.some.inj (hn.symm.trans h))
  · exact .inr (List.mem_of_getElem? ((List.getElem?_set_ne e).trans hn))
theorem set_mem (h : s.runs[c]? = some a) : a' ∈ s.runs.set c a' :=
  List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1)
theorem grows_set (h : s.runs[c]? = some a) (e : a'.party = a.party) (e' : a'.own.1 = a.own.1)
    (k : (∃ q, a'.result = some (some q)) ↔ ∃ q, a.result = some (some q)) {l : List (OnlineRun G)} (hl : ∀ x ∈ l, x.result = none)
    (r : s'.runs = s.runs.set c a' ++ l) (m : s'.fast.marks = s.fast.marks ∧ s'.fast.extra = s.fast.extra) : Grows s s' := by
  refine ⟨fun x hx => ?_, fun no j => ⟨?_, ?_⟩, m⟩
  · rcases mem_set_of (a' := a') h hx with rfl | hx
    exacts [⟨a', r ▸ List.mem_append_left _ (set_mem h), e, e'⟩, ⟨x, r ▸ List.mem_append_left _ hx, rfl, rfl⟩]
  · rintro ⟨x, hx, h1, h2, q, h3⟩
    rcases List.mem_append.1 (r ▸ hx) with hx | hx
    · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      exacts [⟨x, hx, h1, h2, q, h3⟩, ⟨a, List.mem_of_getElem? h, e ▸ h1, e' ▸ h2, k.1 ⟨q, h3⟩⟩]
    · rw [hl x hx] at h3; cases h3
  · rintro ⟨x, hx, h1, h2, h3⟩
    rcases mem_set_of (a' := a') h hx with rfl | hx
    exacts [⟨a', r ▸ List.mem_append_left _ (set_mem h), e.trans h1, e'.trans h2, k.2 h3⟩, ⟨x, r ▸ List.mem_append_left _ hx, h1, h2, h3⟩]
theorem grows_same (r : s'.runs = s.runs) (m : s'.fast.marks = s.fast.marks ∧ s'.fast.extra = s.fast.extra) : Grows s s' :=
  ⟨fun x h => ⟨x, r ▸ h, rfl, rfl⟩, fun _ _ => by unfold Armed; rw [r], m⟩
theorem grows_add (k : a.result = none) : Grows s (s.add a) :=
  ⟨fun x h => ⟨x, List.mem_append_left _ h, rfl, rfl⟩, fun _ _ => ⟨fun ⟨x, hx, h1, h2, q, h3⟩ =>
    (List.mem_append.1 hx).elim (fun hx => ⟨x, hx, h1, h2, q, h3⟩) fun hx => (by
      rw [List.mem_singleton.1 hx, k] at h3; cases h3), fun ⟨x, hx, h⟩ => ⟨x, List.mem_append_left _ hx, h⟩⟩, rfl, rfl⟩
theorem Lowered.grow {key u σ} (L : Lowered g s C key u σ) (h : ∀ j, Armed s' C.no j ↔ Armed s C.no j) : Lowered g s' C key u σ :=
  ⟨L.total, L.guard, fun j => (L.part j).trans (if_congr (and_congr_left' (h j).symm) rfl rfl), L.term⟩
theorem Tied.grow (T : Tied g w s ds p γ b b') (h : Grows s s') : Tied g w s' ds p γ b b' where
  rids := T.rids
  due no D C y hD hC hy j hj hn := T.due no D C y hD hC hy j hj fun x hx e => let ⟨y, hy, e1, e2⟩ := h.runs x hx; e2 ▸ hn y hy (e1.trans e)
  plain := T.plain
  batch C hC S key K ht := ⟨(T.batch C hC S key K ht).1.grow (h.armed _), (T.batch C hC S key K ht).2⟩
  tables := T.tables
  keys j d := by rw [State.Marked, h.side.1]; exact T.keys j d
  extra := h.side.2.trans T.extra
theorem Tied.same (T : Tied g w s ds p γ b b') (h : w'.committed = w.committed) : Tied g w' s ds p γ b b' :=
  ⟨h ▸ T.rids, crowds_same h ds ▸ T.due, crowds_same h ds ▸ T.plain, crowds_same h ds ▸ T.batch, T.tables, T.keys, T.extra⟩

def Off (σ : OutputShares) : Prop := ∀ x, x ≠ .macKeys → x ≠ .pad → x ≠ .part → σ x = 0
theorem Lowered.off {key u σ} (L : Lowered g s C key u σ) (j : Party G) : Off (σ j) := fun x h1 h2 h3 => by
  rw [L.guard j x h2 h3, Pi.smul_apply, Pi.single_eq_of_ne h1, smul_zero]
theorem Tied.off (T : Tied g w s ds p γ b b') (hC : C ∈ w.crowds ds) (j : Party G) : Off (γ C.no j) := by
  rcases ht : C.t with _ | ⟨S, key, K⟩ | _
  · rw [T.plain C hC (by rw [ht]; nofun)]; exact fun _ _ _ _ => rfl
  · exact (T.batch C hC S key K ht).1.off j
  · rw [T.plain C hC (by rw [ht]; nofun)]; exact fun _ _ _ _ => rfl
theorem Off.sub {σ : OutputShares} (h : Off σ) (o : OutputShares) {x : Output} (h1 : x ≠ .macKeys := by nofun) (h2 : x ≠ .pad := by nofun)
    (h3 : x ≠ .part := by nofun) : (o - σ) x = o x := by rw [Pi.sub_apply, h x h1 h2 h3, sub_zero]
theorem batch_blind {i d f k l} (h : C.Does g i d (.send f k) l) (hb : C.t matches .batch ..) {σ : OutputShares} (hσ : Off σ) (o : OutputShares) :
    f.body (o - σ) = f.body o := by
  have nx (τ) : (o - σ) (.nonce τ) = o (.nonce τ) := hσ.sub o
  have u (τ) : (o - σ) (.cross τ) = o (.cross τ) := hσ.sub o
  have coin (τ) : (o - σ) (.noise τ) = o (.noise τ) := hσ.sub o
  have key : (o - σ) .key = o .key := hσ.sub o
  have m : (o - σ) .keyMask = o .keyMask := hσ.sub o
  cases h with
  | key0 ht | key1 ht | key2 ht | key3 ht | hand0 ht => rw [ht] at hb; cases hb
  | tag hn | store hn => exact absurd hb hn
  | load0 => simp only [spreadSent, key, m]
  | load1 | wave3 | wave5 => rfl
  | wave4 => simp only [spreadSent, signW, nx]
  | wave6 => simp only [upList, gvPoints, testShare, nx, u, coin, key]
  | wave7 => simp only [upList, accPoints, coin]
  | wave8 =>
    have e (c τ) : signZ c (o - σ) τ = signZ c o τ := by unfold signZ; simp only [nx, key]
    simp only [Crowd.zSent, e]
theorem batch_stores {i d P l} (h : C.Does g i d P l) (hb : C.t matches .batch ..) (key share) : Ask.store key share ∉ l := by
  cases h with
  | store hn => exact absurd hb hn
  | fail h => exact fun m => by cases h _ m
  | _ => simp
theorem term_alike (t : Task G) (j : Party G) (q : ReadyBatch) {o o' : OutputShares} (h : ∀ x, x ≠ .part → x ≠ .wideMask → o x = o' x) :
    depositShare t j q o = depositShare t j q o' := by
  rw [depositShare, depositShare, h .pad nofun nofun, deposited_congr q (o := o) (o' := o') ⟨h _ nofun nofun, h _ nofun nofun,
    fun _ => ⟨h _ nofun nofun, h _ nofun nofun, h _ nofun nofun⟩⟩]
end MoulinHelped.Adaptive.Gap
