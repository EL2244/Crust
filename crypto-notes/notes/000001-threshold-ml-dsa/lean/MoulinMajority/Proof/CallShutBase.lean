import MoulinMajority.Proof.ByteFill
import MoulinMajority.Proof.CallPlan
import MoulinMajority.Proof.LinkDeferBase
import MoulinMajority.Proof.LinkPureBytes
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteBlame.Road.Cells
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.Byte
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {g : Fix'} {s s' : HiddenStore G}

theorem flat_stream {h : Bool} {v : Drawn} (hv : v ∈ (HiddenStore.flat h).support) (u : Stream) (n : Fin (2 ^ 21)) :
    (u.fill (modulus h) v).draw (modulus h) n = v n := by
  refine Byte.fill_draw u (fun n => ?_) n
  cases h <;> obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv <;> exact ZMod.val_lt _
theorem integer_zero {l : Bytes} (h : ∀ x ∈ l, x = 0) : integer l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show x.val + 256 * integer l = 0
    rw [h x List.mem_cons_self, ih fun y m => h y (List.mem_cons_of_mem _ m)]; rfl
theorem read_zero (a n : ℕ) : integer (Stream.read 0 a n) = 0 := integer_zero fun x hx => by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  unfold nth; split_ifs <;> rfl
theorem firsts_zero (L : List ℕ) (f : ℕ → ℕ) (p : ℕ × ℕ → Bool) (h : ∀ i, f i = 0) (n : ℕ) :
    (((L.map fun i => (f i, i)).filter p).getD n 0).1 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  rcases e : ((L.map fun i => (f i, i)).filter p)[n]? with _ | y
  · rfl
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 (List.mem_of_getElem? e)).1
    exact h i
theorem kept_fun : Stream.kept = fun (s : Stream) m start => ((List.range (2 ^ 22 + 1024)).map fun i =>
    (integer (s.read (start + (m.log2 + 1 + 7) / 8 * i) ((m.log2 + 1 + 7) / 8)) % 2 ^ (m.log2 + 1), i)).filter (·.1 < m) := rfl
theorem draw_zero (m n : ℕ) : Stream.draw 0 m n = 0 := by
  rw [Defer.draw_fun, kept_fun]
  beta_reduce
  generalize List.range (2 ^ 22 + 1024) = L
  exact firsts_zero L _ _ (fun i => by rw [read_zero, Nat.zero_mod]) n
theorem read_length (u : Stream) (a n : ℕ) : (u.read a n).length = n := by simp [Stream.read]
theorem of_given {p : PMF α} {E : α → Prop} (hne : ∃ x ∈ p.support, E x) {x : α} (hx : x ∈ (given p E).support) : E x := by
  unfold given at hx
  rw [dif_pos (by obtain ⟨x, h1, h2⟩ := hne; exact ⟨x, h2, h1⟩)] at hx
  exact ((PMF.mem_support_filter_iff _).1 hx).1
theorem lawful_dith (L : Lawful g) (y r d) (h : ∃ u : Fin 8 → Stream, ditherOf r (nth u) = d) :
    ditherOf r (nth (onCells g (.dither y r d))) = d :=
  of_given (E := fun s : Fin 8 → Stream => ditherOf r (nth s) = d)
    (h.imp fun _ e => ⟨PMF.mem_support_uniformOfFintype _, e⟩) (L (.dither y r d))

theorem noDraw_own (x : Place) : NoDraw (s.own x) := by
  unfold HiddenStore.own; split
  exacts [noDraw_map _ (noDraw_call _), noDraw_map _ (noDraw_call _), noDraw_call _]
theorem noDraw_ask (f : Fun) : NoDraw (s.ask f) := by
  cases f
  · exact noDraw_call _
  · simp only [HiddenStore.ask]; split
    exacts [noDraw_own _, noDraw_call _]
  · exact noDraw_call _
theorem noDraw_gAt (e w y) : NoDraw (s.gAt e w y) := by cases e; exacts [noDraw_own _, noDraw_ask (.g _ _)]
theorem noDraw_prfAt (i e w y) : NoDraw (HiddenStore.prfAt i e w y) := by cases e <;> exact noDraw_call _
theorem at_eval {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} (h : NoDraw p) {P : α → Prop} (u : P (eval g p)) :
    At g P p := fun r m => by rw [fixed_eval g h, PMF.mem_support_pure_iff] at m; exact m ▸ u
theorem at_sample {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : PMF α} {P : α → Prop} (u : ∀ a ∈ p.support, P a) :
    At g P (sample p) := fun r m => u r (by rwa [show fixed g (sample p : Prog Z V α) = p from PMF.bind_pure p] at m)
theorem own_congr {x : Place} (h : s'.fixed.lookup x = s.fixed.lookup x) : s'.own x = s.own x := by unfold HiddenStore.own; rw [h]

variable {A B : Type} [BEq A] [LawfulBEq A] {l l' : List (A × B)} {a : A} {b : B}
theorem lookup_mem (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h; simp [e]
omit [LawfulBEq A] in
theorem lookup_left (h : (l.lookup a).isSome) : (l ++ l').lookup a = l.lookup a := by
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 h; rw [List.lookup_append, e]; rfl
theorem lookup_off (h : ∀ p ∈ l', p.1 ≠ a) : (l ++ l').lookup a = l.lookup a := by
  rw [List.lookup_append, (List.lookup_eq_none_iff (l := l')).2 fun p m => by simpa using (h p m).symm, Option.or_none]
omit [LawfulBEq A] in
theorem lookup_right (h : l.lookup a = none) : (l ++ l').lookup a = l'.lookup a := by rw [List.lookup_append, h]; rfl
theorem lookup_some (m : (a, b) ∈ l) : (l.lookup a).isSome := List.lookup_isSome_iff.2 ⟨_, m, by simp⟩
theorem lookup_nodup (n : (l.map (·.1)).Nodup) (m : (a, b) ∈ l) : l.lookup a = some b := by
  obtain ⟨b', e⟩ := Option.isSome_iff_exists.1 (lookup_some m)
  rw [e, (Prod.mk.inj (List.inj_on_of_nodup_map n (lookup_mem e) m rfl)).2]
theorem encode_append (x y : List Bytes) : encode (x ++ y) = encode x ++ encode y := List.flatMap_append
theorem last_inj {y y' : List Bytes} {j j' : ℕ} (hj : j < 8) (hj' : j' < 8) (e : encode (y ++ [le 2 j]) = encode (y' ++ [le 2 j'])) :
    encode y = encode y' ∧ j = j' := by
  rw [encode_append, encode_append] at e
  obtain ⟨e1, e2⟩ := List.append_inj' e (by simp [encode_cons, encode_nil, le_length])
  exact ⟨e1, le_inj (by omega) (by omega) (Pure.enc_one e2)⟩
theorem prefix_eq {x x' : Bytes} {y : List Bytes} (h : x.length = 64) (h' : x'.length = 64) (e : encode [x'] <+: encode (x :: y)) :
    x' = x := by
  rw [show encode (x :: y) = encode [x] ++ encode y from encode_append [x] y] at e
  exact Pure.enc_one (List.prefix_of_prefix_length_le e (List.prefix_append ..) (by simp [encode_cons, h, h']) |>.eq_of_length
    (by simp [encode_cons, h, h']))
theorem mem_points {c y r d} {x : Place × Stated × ℕ} : x ∈ (Disclosure.dither y r d).points c ↔
    ∃ j < 8, x = ((2, c, label "dither", encode (y ++ [le 2 j])), .dither (c, encode y) r d, j) := by
  simp only [Disclosure.points, List.mem_map, List.mem_range]
  exact exists_congr fun j => and_congr_right fun _ => eq_comm
theorem points_nodup (c y r d) : (((Disclosure.dither y r d).points c).map (·.1)).Nodup := by
  simp only [Disclosure.points, List.map_map]
  refine List.Nodup.map_on (fun j m j' m' e => ?_) List.nodup_range
  exact (last_inj (List.mem_range.1 m) (List.mem_range.1 m') (by simpa using e)).2
theorem spot_label {z : StreamId} {y} (h : z.input = some y) : label y.1 ∉ ["key", "seed", "dither"].map label := by
  have ok := (input_ok h).1
  have : y.1 ∉ ["key", "seed", "dither"] := by
    obtain ⟨u, b, i, j⟩ := z
    cases u <;> cases b <;> simp only [StreamId.input, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp
  intro m
  obtain ⟨w, mw, e⟩ := List.mem_map.1 m
  exact this (Pure.label_inj ((by decide : ∀ w ∈ ["key", "seed", "dither"], w ∈ labels) w mw) ok e ▸ mw)
theorem pad_label : label "pad" ∉ ["key", "seed", "dither"].map label := by decide
end MoulinMajority.ByteBlame.Road.Cells
