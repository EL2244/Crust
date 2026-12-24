import MoulinMajority.Sealed.Adaptive.Moves.Witness.StepsParts
/-! # The steps of a machine at a table: the start of a run -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {i j : Party G} {h x : Party G → Dig} {t : Task G} {y : List Bytes} {name : Bytes}

theorem mem_placed {s : Finset (Party G)} : j ∈ placed t s ↔ j ∈ s := by
  simp only [placed, List.mem_append, mem_sort, mem_sdiff, mem_inter]; tauto
theorem mates_sub (m : j ∈ mates i t) : j ∈ everyone t := by
  cases t with
  | keygen => exact mem_union_left _ (mem_of_mem_erase m)
  | batch => exact absurd m (notMem_empty _)
  | reshare =>
    unfold mates at m; dsimp only at m; split_ifs at m
    exacts [mem_of_mem_erase m, mem_union_right _ m]
theorem zip_look (f : Party G → Ct) (l : List (Party G)) : ((l.zip (l.map f)).lookup j).getD 0 = if j ∈ l then f j else 0 := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    by_cases u : j = k
    · subst u; simp
    · rw [List.map_cons, List.zip_cons_cons, List.lookup_cons, beq_false_of_ne u]; simpa [u] using ih
theorem lookup_map {l : List (Bytes × Record G)} {n key r} (e : l.lookup n = some (key, r)) : (l.map fun z => (z.1, z.2.1)).lookup n = some key := by
  induction l with
  | nil => cases e
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    rw [List.map_cons, List.lookup_cons] at *
    split at e <;> rename_i c <;> simp only [c]
    exacts [congrArg (fun z => some z.1) (Option.some.inj e), ih e]
variable (i t y) in
/-- The draw of a start. -/
abbrev sourceOf : Source := (2 ^ 64 * ((y.getD 1 []).headD 0).val + 2 ^ 72 * (if i ∈ t.receivers then 1 else 0), 0)
theorem old_new (mi : i ∈ G.members 0) : i ∉ G.members 1 := fun u => absurd ((mem_filter.1 mi).2.symm.trans (mem_filter.1 u).2) (by decide)
theorem order_open (hG : Ready G) (ap : Apart T K o x) (hp : Parts T K o x t y name) (mi : i ∈ everyone t) {l : List (Bytes × KeyInfo)} {p}
    (hold : ∀ key ∈ keyIn t, i ∈ t.parties → l.lookup name = some key) :
    eval o (order (keysOf K x) (eval o (T.cohorts (keysOf K x))) i l (.open p (encode y) 0 0 (if i ∈ t.receivers then keyIn t else none))) = .start p t (sourceOf i t y) y := by
  obtain ⟨b₁, b₂, back⟩ := parts_brief hG hp
  have sh := parts_shape hp
  cases hp with
  | one =>
    have c : G.committee i = 0 := (mem_filter.1 ((mem_union.1 mi).resolve_right (notMem_empty _))).2
    have k : (((partsOne T K o x).getD 1 []).headD 0).val = 1 := rfl
    have n : i ∉ (born G).receivers := notMem_empty _
    simp only [order, back, Option.getD_some, k, c, if_true, ne_eq, show ¬ (1 = 3) by decide, not_false_eq_true, if_neg n, sourceOf]
    unfold startOn
    rw [if_pos ⟨ap.1.mono (by simp), nofun, b₁, b₂⟩, show shape _ 0 0 = _ from sh]; rfl
  | two key name w home hn hw =>
    obtain ⟨j₀, m₀⟩ := hG.2.1
    have ne : hashAt T K o x 0 ≠ hashAt T K o x 1 := fun e => absurd ((mem_filter.1 m₀).2.symm.trans (ap.2 j₀ (by rw [(mem_filter.1 m₀).2]; exact e))) (by decide)
    have go (s joins) (u : joins = true ↔ i ∉ G.members 0) : eval o (startOn (keysOf K x) i p (handedParts G (hashAt T K o x 0) name (hashAt T K o x 1) w) s (some key) joins 0 1) =
        .start p (handed G key) s (handedParts G (hashAt T K o x 0) name (hashAt T K o x 1) w) := by
      unfold startOn
      rw [if_pos ⟨ap.1, fun _ => rfl, b₁, b₂⟩, show shape _ 0 1 = _ from (congrArg (shape _ · 1) home).symm.trans sh]
      refine (eval_map ..).trans ?_
      rw [eval_of hw]; exact if_pos ⟨rfl, u, ne⟩
    have k : (((handedParts G (hashAt T K o x 0) name (hashAt T K o x 1) w).getD 1 []).headD 0).val = 3 := rfl
    by_cases n : i ∈ (handed G key).receivers
    · have c : G.committee i = 1 := (mem_filter.1 n).2
      simp only [order, back, Option.getD_some, k, if_pos n, keyIn, Option.some_or, Option.elim_some, home, ne_eq, show ¬ (3 = 1) by decide, if_false, not_true_eq_false,
        Option.isSome_some, if_true, c, sourceOf]
      exact go _ _ (iff_of_true rfl fun u => old_new u n)
    · have m : i ∈ G.members 0 := (mem_union.1 mi).resolve_right n
      obtain ⟨j₁, m₁⟩ := hG.2.2.1
      have q (j : Party G) : eval o (T.cohorts (keysOf K x)) (G.committee j) = hashAt T K o x 1 ↔ G.committee j = 1 := by
        rw [cohorts_own]; exact ⟨ap.2 j, fun e => by rw [e]⟩
      obtain ⟨b, hb⟩ := min_of_mem (s := univ.filter fun j => eval o (T.cohorts (keysOf K x)) (G.committee j) = hashAt T K o x 1) (a := j₁)
        (mem_filter.2 ⟨mem_univ _, (q _).2 (mem_filter.1 m₁).2⟩)
      have e : G.committee b = 1 := (q b).1 (mem_filter.1 (mem_of_min hb)).2
      have five : (handedParts G (hashAt T K o x 0) name (hashAt T K o x 1) w).getD 5 [] = name := rfl
      have six : (handedParts G (hashAt T K o x 0) name (hashAt T K o x 1) w).getD 6 [] = hashAt T K o x 1 := rfl
      simp only [order, back, Option.getD_some, k, five, six, if_neg n, Option.none_or, hold key rfl m, Option.elim_some, home, ne_eq, show ¬ (3 = 1) by decide, if_false,
        not_true_eq_false, Option.isSome_none, Bool.false_eq_true, hb, sourceOf]
      exact (congrArg (fun r => eval o (startOn _ i p _ _ (some key) false 0 r)) e).trans (go _ _ (by simp [m]))
theorem admits_at (hG : Ready G) (ev : T.Even K) (hp : Parts T K o x t y name) {s : Store G} (pk : s.2.pk = keysOf K x) (κ) : eval (answers T K o i s) (admits t κ y) = true := by
  have at' (ρ) (ne : (G.members ρ).Nonempty) : List.ofFn (eval (answers T K o i s) (wish (.old κ (.hash (cohort ρ))))) = hashAt T K o x ρ := by
    rw [← at_cohort hG.1 ev ne, ← pk]; rfl
  unfold admits
  rw [eval_bind, eval_bind, eval_pure]
  cases hp with
  | one => exact decide_eq_true ⟨(at' 0 hG.2.1).symm, show ([1] : Bytes) ≠ [3] by decide⟩
  | two key name w home => exact decide_eq_true ⟨(at' 0 hG.2.1).symm.trans (by rw [← home]; rfl), rfl, (at' 1 hG.2.2.1).symm⟩
/-- The coins of a ciphertext at the values ω of the points. -/
def coinsAt (ω : (z : Oracle G) → Oracle.Ans G z) (i : Party G) (hedge : Dig) (u : Source) (d : Deal G) (j : Party G) : Short :=
  ω (.inr (.coins (ω (.inl (.inr (.secret (ω (.inl (.inr (.draw hedge u)))) i (u.1 % 2 ^ 64))))) d i j))
theorem usedBy_sends (ω spare hedge u d) (l : List (Party G)) (b : Purse G) : let c (j) := encaps (gear K G) (b.pk j) (coinsAt ω i hedge u d j)
    usedBy K i ω ((l.mapM fun j => wish (.send u d j)).via (Wish.real i spare hedge)) b = (l.map fun j => (c j).1, { b with made := b.made ++ l.map fun j => ((j, (c j).1), (c j).2) }) := by
  induction l generalizing b with
  | nil => exact Prod.ext rfl (by simp; rfl)
  | cons j l ih =>
    intro c
    rw [List.mapM_cons, Hop.via_bind, usedBy_bind,
      show usedBy K i ω ((wish (.send u d j)).via (Wish.real i spare hedge)) b = ((c j).1, { b with made := b.made ++ [((j, (c j).1), (c j).2)] }) from rfl,
      Hop.via_bind, usedBy_bind, ih]
    exact Prod.ext rfl (by simp [c]; rfl)
theorem coins_at (hG : Ready G) (ev : T.Even K) (hp : Parts T K o x t y name) (mi : i ∈ everyone t) (mj : j ∈ everyone t) :
    encaps (gear K G) (keysOf K x j) (coinsAt (pointAt T o (keysOf K x)) i (h i) (sourceOf i t y) ⟨bare t, y⟩ j) = capsule K t o h x y i j := by
  have br (a) : Brief [keysOf K x a] := brief_one (by rw [key_length ev]; norm_num)
  have kd := ((y.getD 1 []).headD 0).2
  have b : (if i ∈ t.receivers then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
  have z : (sourceOf i t y).1 % 2 ^ 64 = 0 := by dsimp only; omega
  have e₁ : Fin.ofNat 256 ((sourceOf i t y).1 / 2 ^ 64) = (y.getD 1 []).headD 0 := Fin.ext (by rw [Fin.val_ofNat]; dsimp only; omega)
  have e₂ : Fin.ofNat 256 ((sourceOf i t y).1 / 2 ^ 72) = if i ∈ t.receivers then 1 else 0 := Fin.ext (by
    rw [Fin.val_ofNat, apply_ite Fin.val]; dsimp only; split_ifs <;> simp only [Fin.val_one, Fin.val_zero] <;> omega)
  have same : everyone (bare t) = everyone t ∧ (bare t).receivers = t.receivers := by cases t <;> exact ⟨rfl, rfl⟩
  unfold coinsAt capsule
  rw [at_input (z := .draw (h i) (sourceOf i t y)) rfl (if_pos (by dsimp only; omega)), z, e₁, e₂, at_input (z := .secret _ i 0) rfl (if_pos ⟨br i, by norm_num⟩),
    at_further (z := .coins _ ⟨bare t, y⟩ i j) (fun _ => rfl) (if_pos ⟨parts_names hG hp, same.1 ▸ mi, same.1 ▸ mj, br j⟩)]
  dsimp only
  rw [same.2]; rfl
/-- The start of a run. An old party of the resharing holds the share v and the names κ under the name in the task. -/
theorem step_open (hG : Ready G) (ev : T.Even K) (ap : Apart T K o x) (hp : Parts T K o x t y name) (mi : i ∈ everyone t) {s : Machine G} (pk : s.1.2.pk = keysOf K x) (hedge : s.1.1.2 = h i)
    {p} (free : s.2.procs p = none) {v} {κ : Ring G} (new : κ.new = t.receivers)
    (hold : ∀ key ∈ keyIn t, i ∈ t.parties → ∃ κ₀ : Ring G, s.2.named.lookup name = some (key, v, κ₀) ∧ κ₀.of = κ.of) (bare : keyIn t = none ∨ i ∉ t.parties → v = 0 ∧ κ.of = fun _ => none) :
    stepAt T K o i s (.inr (.open p (encode y) 0 0 (if i ∈ t.receivers then keyIn t else none))) =
      ({ word := .nonce (nonceOf T K o i t y s.1), cts := (placed t (mates i t)).map fun j => (capsule K t o h x y i j).1, trusts := if i ∈ t.parties then none else (keyIn t).map (name, ·) },
        started K o i h x t y s.1, { s.2 with procs := update s.2.procs p (some (seatZero T K o i h x t y s.1 v κ)) }) := by
  have sh : (gear K G).shape y t.committee (target t) = some (Moves.bare t, name) := parts_shape hp
  have hd : s.2.holds (gear K G) i t y = some (v, κ) := by
    obtain ⟨of, R⟩ := κ
    obtain rfl : R = _ := new
    rw [Desk.holds, sh, Option.bind_some, if_pos rfl]
    cases e : keyIn t with
    | none =>
      obtain ⟨rfl, rfl⟩ : v = 0 ∧ of = fun _ => none := bare (.inl e)
      cases hp
      exacts [rfl, nomatch e]
    | some key =>
      dsimp only; split_ifs with m
      · obtain ⟨κ₀, a, rfl⟩ := hold key e m
        rw [a]; exact if_pos rfl
      · obtain ⟨rfl, rfl⟩ : v = 0 ∧ of = fun _ => none := bare (.inr m)
        rfl
  have od : eval o (ordered (eval o (T.cohorts s.1.2.pk)) i s (.inr (.open p (encode y) 0 0 (if i ∈ t.receivers then keyIn t else none)))) = .inr (.start p t (sourceOf i t y) y) := by
    refine (eval_map ..).trans (congrArg _ ?_)
    rw [pk]; exact order_open hG ap hp mi fun key e m => let ⟨_, a, _⟩ := hold key e m; lookup_map a
  have cap : ∀ j ∈ placed t (mates i t), encaps (gear K G) (s.1.2.pk j) (coinsAt (pointAt T o s.1.2.pk) i s.1.1.2 (sourceOf i t y) ⟨Moves.bare t, y⟩ j) = capsule K t o h x y i j := fun j m => by
    rw [pk, hedge]; exact coins_at hG ev hp mi (mates_sub (mem_placed.1 m))
  rw [stepAt_eq, od]
  simp only [Desk.step, hd]
  rw [if_pos ⟨free, parts_ok hG hp, mi⟩, Hop.via_bind, usedBy_bind, used_unsent (p := admits t κ y) ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, admits_at hG ev hp pk, if_neg (by simp),
    Hop.via_bind, usedBy_bind, used_unsent (p := wish (.old κ (.nonce _))) (.one trivial), Hop.via_bind, usedBy_bind, usedBy_sends, sh,
    List.map_congr_left fun j m => congrArg Prod.fst (cap j m), List.map_congr_left fun j m => congrArg (fun c : Ct × Short => ((j, c.1), c.2)) (cap j m)]
  refine congrArg (fun f => ((_ : Said G), (_ : Store G), ({ s.2 with procs := update s.2.procs p (some ⟨_, _, _, f⟩) } : Desk G))) (funext fun j => (zip_look ..).trans ?_)
  simp only [mem_placed, only]
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
