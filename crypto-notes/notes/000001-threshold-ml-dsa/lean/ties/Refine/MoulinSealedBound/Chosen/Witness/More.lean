import Refine.MoulinSealedBound.Chosen.WitnessMore
import Refine.MoulinSealedBound.Chosen.Witness.Met
import Refine.MoulinSealedBound.Chosen.Witness.Refuses
/-! # The new powers and the test of the caller: proofs -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sessions (types)
open Refine.Moulin (Tables Rest upper slice Laid Formed part)
set_option exponentiation.threshold 2100
namespace More
theorem after_some {β γ : Type} {r : Result β} {f : β → Option γ} {y : γ} (h : MoulinSealedBound.after r f = some y) : ∃ x, r = .ok x ∧ f x = some y := by
  unfold MoulinSealedBound.after at h
  split_ifs at h with c
  exact ⟨_, c.choose_spec, h⟩
abbrev KK := Refine.Moulin.Witness.scheme
/-- Seeds under which the bytes chosen list the true key of machine 1 alone. -/
def other (j : Party four) : Dig := fun _ => if j.val = 1 then 1 else 9
/-- The code answers a start on bytes that list a false key for each other member, honest ones too. Only the test of the caller refuses. -/
theorem answers (wide : System.Platform.numBits = 64) (r d hedge) : let X := tablesOf KK r d; letI := X.ext; let pk j := (KK.gen (other j)).1
    ∃ task c source s m, (∀ j : Party four, j ≠ at4 1 → keyAt chosen j ≠ pk j) ∧ ¬ Approved site pk chosen ∧
      sealed.Source.new (arr _ (0 : Dig)) (arr _ hedge) ⟨BitVec.ofFin (0 : Fin (2 ^ 64))⟩ = .ok source ∧ committee.Committee.read (slice chosen) = .ok (some c) ∧
      sealed.party.KeyGen.start c (arr _ (other (at4 1))) (slice task) source = .ok (.Ok (s, m)) ∧
      opens site X pk (at4 1) (other (at4 1)) hedge {} 0 task 0 0 chosen = some ({}, {}) := by
  intro X pk
  letI := X.ext
  have suits : Suits site four KK := ⟨four_laid, Refine.Moulin.Witness.sized, fun _ => List.length_replicate, wide⟩
  obtain ⟨y, w, u, s, b, e, hy, -, hw⟩ := starts making_holds r d suits hedge (at4 1) (by decide)
  have bad : ∀ j : Party four, j ≠ at4 1 → keyAt chosen j ≠ pk j := by
    intro j hj e
    rw [chosen_key] at e
    have := (List.replicate_right_inj (by omega)).1 e
    revert this hj; fin_cases j <;> decide
  have no : ¬ Approved site pk chosen := fun h => bad (at4 2) (by decide) (h.2 _ (by rw [show site.home = 0 from rfl, four_on]; decide))
  have nonce : y ≠ {} := by rintro rfl; cases hy
  have c1 : ¬ (({} : Bench four).procs 0 ≠ none ∨ at4 1 ∉ four.members site.home) := by
    rw [show site.home = 0 from rfl, four_on]; simp
  have dec := Byte.decode_encode _ ((short_task (X.hashOf "cohort" [chosen])).trans (Nat.pow_lt_pow_right (by decide) (by decide)))
  have c2 : part (encode (making site four (List.ofFn (X.hashOf "cohort" [chosen])))) 1 = [1] := by rw [Refine.Moulin.part, dec]; rfl
  have c3 : Approved site (fun j => (X.K.gen (apart j)).1) chosen :=
    ⟨by have := congrArg (List.take 2) (takes (at4 1)).2.1; simpa [List.take_take] using this, (takes (at4 1)).2.2.2.2.1⟩
  simp only [step] at e
  unfold opens at e
  dsimp only at e
  rw [if_neg c1] at e
  obtain ⟨source, e1, e⟩ := after_some e
  rw [if_pos c2, if_neg (not_not.2 c3)] at e
  obtain ⟨o, e2, e⟩ := after_some e
  cases o with
  | none => dsimp only at e; split_ifs at e; cases e; exact absurd rfl nonce
  | some c =>
    obtain ⟨z, e3, e⟩ := after_some e
    cases z with
    | Err a => cases e; exact absurd rfl nonce
    | Ok z =>
      refine ⟨_, c, source, z.1, z.2, bad, no, e1, e2, e3, ?_⟩
      unfold opens
      dsimp only
      rw [if_neg c1]
      unfold MoulinSealedBound.after
      rw [dif_pos ⟨_, e1⟩]
      beta_reduce
      exact (if_pos c2).trans (if_pos no)

/-- 128 members, threshold 86, 42 corrupt. -/
def big : Setup := ⟨128, 2 ^ 70, 2 ^ 23, 2 ^ 64, 1, 2 ^ 64, univ.filter (·.val < 42), fun _ => 0, fun j => j.val + 1, fun _ => 86, fun _ => .c32⟩
theorem big_on : big.members 0 = univ := by ext j; simp [Setup.members, big]
theorem big_off {ρ : ℕ} (h : ρ ≠ 0) : big.members ρ = ∅ := eq_empty_of_forall_notMem fun _ m => h (mem_filter.1 m).2.symm
set_option maxRecDepth 100000 in
theorem big_laid : Laid big := by
  refine ⟨⟨fun j => ⟨Nat.le_add_left .., by have : j.val < 128 := j.2; show j.val + 1 ≤ 128; omega⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, ?_⟩⟩, fun ρ => ?_⟩
  all_goals by_cases h : ρ = 0
  · rw [h, big_on]; exact ⟨by decide +kernel, .inr ⟨by decide, by decide +kernel, rfl⟩⟩
  · rw [big_off h]; exact ⟨by simp, .inl rfl⟩
  · rw [h, big_on]; decide +kernel
  · rw [big_off h]; simp
/-- The premises of the quantum bounds hold on the code at real size, with 2^128 calls in depth 2^32 and 2^58 steps. -/
theorem real (wide : System.Platform.numBits = 64) : Suits site big Refine.Moulin.Witness.scheme ∧ Fits big (2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 128) + 4 * 2 ^ 58) (2 ^ 58 + big.n) ∧ #big.corrupt = 42 ∧ big.f 0 = 42 :=
  ⟨⟨big_laid, Refine.Moulin.Witness.sized, fun _ => List.length_replicate, wide⟩, ⟨⟨big_laid.ok, by norm_num [big], by norm_num [big], by norm_num [big]⟩, ⟨by norm_num [big], by norm_num [big], by norm_num [big], by norm_num [moves, big]⟩,
    by norm_num [own, big]⟩, by decide +kernel, by decide +kernel⟩
abbrev second : Bytes := Refine.Moulin.Witness.committeeBytes 4 1
theorem second_key (j : Party four) : keyAt second j = List.replicate 1568 (.ofNat 256 j.val) := Refine.Moulin.Witness.committee_key (n := 4) (p := j.val) 1 j.2
theorem takes2 (j : Party four) : site.Takes (fun j => (KK.gen (apart j)).1) KK j second := by
  have t := takes j
  refine ⟨by rw [show site.home = 0 from rfl, four_on]; decide +kernel, by rw [Site.header, show site.home = 0 from rfl, four_on]; decide +kernel, fun k m => by rw [second_key]; exact List.length_replicate,
    fun a ha c hc u => t.2.2.2.1 ha hc (by rw [chosen_key, chosen_key]; rw [second_key, second_key] at u; exact u), fun k m => by rw [second_key, ← chosen_key]; exact t.2.2.2.2.1 k m,
    fun k _ => by rw [second_key]; exact List.length_replicate⟩
theorem short_second : second.length < 2 ^ 60 := by decide +kernel
theorem differ : chosen ≠ second := fun e => absurd (List.append_inj' e rfl).2 (by decide)
theorem starts2 (r d) (h : Suits site four KK) (hedge j) (hj : j ∉ four.corrupt) :
    let X := tablesOf KK r d; let pk j := (X.K.gen (apart j)).1
    ∃ y w u, step site X pk j (apart j) hedge {} (.inr (.open 0 (encode (making site four (List.ofFn (X.hashOf "cohort" [second])))) 0 0 second)) = some (y, w) ∧ y.word = .nonce u := by
  intro X pk
  let M : Machine four := ⟨site, X, fun x => x.law.support_nonempty.some, fun x => x.law.support_nonempty.some, apart, j, 0, hedge⟩
  have mem : j ∈ four.members 0 := by rw [four_on]; exact mem_univ _
  have dec := Byte.decode_encode _ ((short_task (X.hashOf "cohort" [second])).trans (Nat.pow_lt_pow_right (by decide) (by decide)))
  obtain ⟨At, -, hO, -⟩ := making_holds four M h
  have kp : M.Keeps ⟨apart j, M.pk, []⟩ := ⟨rfl, rfl, hj⟩
  obtain ⟨w, e₁, e₂, e₃, -⟩ := hO ⟨apart j, M.pk, []⟩ {} {} 0 _ 0 0 second (short_task _) short_second (by rw [Refine.Moulin.part, dec]; rfl) kp ⟨rfl, .nil, rfl, fun _ => .none⟩
  have ok : (MoulinMajority.Task.keygen 0 : MoulinMajority.Task four).Ok := ⟨subset_rfl, ⟨j, mem⟩, by show 3 ≤ #(four.members 0); rw [four_on]; decide, trivial⟩
  rw [Machine.order_make (M := M) (cx := M.cx second) (short_task _) ⟨rfl, ((Machine.takes_iff (M := M) h (mem_sdiff.2 ⟨mem, hj⟩)).1 (takes2 j)).1.labels h, takes2 j, List.length_ofFn⟩,
    Machine.runs_make kp _ _ short_second, if_pos ⟨⟨rfl, ok, mem_union_left _ mem⟩, rfl⟩] at e₂
  exact ⟨w.1, w.2, _, e₁, congrArg (·.word) e₂⟩
/-- Two honest members start on different bytes under one directory. -/
theorem split (wide : System.Platform.numBits = 64) (r d hedge) : let X := tablesOf KK r d; let pk j := (X.K.gen (apart j)).1
    ∃ a b t t', a ≠ b ∧ (∃ y w u, step site X pk (at4 1) (apart (at4 1)) hedge {} (.inr (.open 0 t 0 0 a)) = some (y, w) ∧ y.word = .nonce u) ∧
      ∃ y w u, step site X pk (at4 2) (apart (at4 2)) hedge {} (.inr (.open 0 t' 0 0 b)) = some (y, w) ∧ y.word = .nonce u := by
  intro X pk
  have suits : Suits site four KK := ⟨four_laid, Refine.Moulin.Witness.sized, fun _ => List.length_replicate, wide⟩
  obtain ⟨y, w, u, -, -, e, hy, -⟩ := starts making_holds r d suits hedge (at4 1) (by decide)
  exact ⟨chosen, second, _, _, differ, ⟨y, w, u, e, hy⟩, starts2 r d suits hedge (at4 2) (by decide)⟩
/-- A KEM that refuses one string of full length. -/
def strict : MoulinMajority.Kem := { Refine.Moulin.Witness.scheme with
  gen := fun d => (List.replicate 1568 (max (d 0) 1), []), key := fun y => y.length = 1568 ∧ y ≠ List.replicate 1568 0 }
theorem strict_suits (wide : System.Platform.numBits = 64) : Suits site four strict :=
  ⟨four_laid, ⟨fun _ => List.length_replicate, fun _ _ _ => List.length_replicate, fun _ => Iff.rfl⟩, fun x => ⟨List.length_replicate, fun e => by
    have := (List.replicate_right_inj (by omega)).1 e
    have h : (1 : Fin 256) ≤ max (x 0) 1 := le_max_right ..
    rw [this] at h; exact absurd h (by decide)⟩, wide⟩
/-- The first case of the control is met on approved bytes of the right form with distinct keys, so the refusal is the code's. -/
theorem refused_by_code (wide : System.Platform.numBits = 64) (r d hedge task) (ht : task.length < 2 ^ 60) (h1 : part task 1 = [1]) :
    let X := tablesOf strict r d; let pk j := (X.K.gen (apart j)).1
    Approved site pk chosen ∧ Refine.Moulin.Formed 3 4 chosen ∧ opens site X pk (at4 1) (apart (at4 1)) hedge {} 0 task 0 0 chosen = some ({}, {}) := by
  intro X pk
  refine ⟨⟨by have := congrArg (List.take 2) (takes (at4 1)).2.1; simpa [List.take_take] using this, fun j m => ?_⟩, Refine.Moulin.Witness.committee_formed 0 (by omega),
    refuses_holds four site X apart (at4 1) hedge 0 task 0 0 chosen (strict_suits wide) (by decide) ht short_chosen h1
      (.inl ⟨at4 0, by rw [show site.home = 0 from rfl, four_on]; decide, fun k => k.2 (chosen_key _)⟩)⟩
  have := (mem_sdiff.1 m).2
  rw [chosen_key]
  fin_cases j
  exacts [absurd (by decide) this, rfl, rfl, rfl]
theorem after_map {β γ : Type} (r : Result β) (f f' : β → Option γ) (g : γ → γ) (h : ∀ x, f' x = (f x).map g) : MoulinSealedBound.after r f' = (MoulinSealedBound.after r f).map g := by
  unfold MoulinSealedBound.after
  split_ifs
  · exact h _
  · rfl
/-- A start of key generation does not read the stored shares, so a machine that holds a share starts on a second description as a new one does. -/
theorem again {G : Setup} (T : Site) (X : Tables) (pk i seed hedge) (d : Bench G) (l p task period u about) (h1 : part task 1 = [1]) :
    opens T X pk i seed hedge { d with shares := l } p task period u about = (opens T X pk i seed hedge d p task period u about).map fun z => (z.1, { z.2 with shares := l }) := by
  unfold opens
  dsimp only
  by_cases c : d.procs p ≠ none ∨ i ∉ G.members T.home
  · rw [if_pos c, if_pos c]; rfl
  rw [if_neg c, if_neg c]
  refine after_map _ _ _ _ fun source => ?_
  rw [if_pos h1, if_pos h1]
  by_cases a : ¬ Approved T pk about
  · rw [if_pos a, if_pos a]; rfl
  rw [if_neg a, if_neg a]
  refine after_map _ _ _ _ fun o => ?_
  cases o with
  | none => dsimp only; split_ifs <;> rfl
  | some c =>
    refine after_map _ _ _ _ fun z => ?_
    cases z with
    | Err => rfl
    | Ok z => dsimp only; split_ifs <;> rfl

theorem suits (wide : System.Platform.numBits = 64) : Suits site four KK := ⟨four_laid, Refine.Moulin.Witness.sized, fun _ => List.length_replicate, wide⟩
theorem short_parts : ∀ {l : List Bytes}, (∀ p ∈ l, p.length ≤ 200) → (encode l).length ≤ 2000 * l.length
  | [], _ => le_rfl
  | p :: l, h => by
    have a := h p List.mem_cons_self; have b := short_parts fun q m => h q (List.mem_cons_of_mem _ m)
    have c : (8 * p.length).log2 ≤ 8 * p.length := Nat.log2_le_self _
    simp only [encode_form, List.flatMap_cons, List.length_append, List.length_cons, List.length_reverse, le, List.length_map, List.length_range] at b ⊢
    omega
theorem answers_strong (wide : System.Platform.numBits = 64) : ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (seeds : Party G → Dig) (i : Party G) (y : Bytes), Suits T G K ∧
    i ∈ G.members T.home \ G.corrupt ∧ Formed (G.threshold T.home) #(G.members T.home) y ∧ (∃ j ∈ G.members T.home \ G.corrupt, j ≠ i ∧ keyAt y j ≠ (K.gen (seeds j)).1) ∧
    ∀ r d hedge, let X := tablesOf K r d
      ∃ task w u, task.length < 2 ^ 60 ∧ opens T X (keyAt y) i (seeds i) hedge {} 0 task 0 0 y = some w ∧ w.1.word = .nonce u ∧
        opens T X (fun j => (K.gen (seeds j)).1) i (seeds i) hedge {} 0 task 0 0 y = some ({}, {}) := by
  have bad : ∀ j : Party four, j ≠ at4 1 → keyAt chosen j ≠ (KK.gen (other j)).1 := by
    intro j hj e
    rw [chosen_key] at e
    have := (List.replicate_right_inj (by omega)).1 e
    revert this hj; fin_cases j <;> decide
  have m2 : at4 2 ∈ four.members site.home \ four.corrupt := by rw [show site.home = 0 from rfl, four_on]; decide
  refine ⟨four, site, KK, other, at4 1, chosen, suits wide, by rw [show site.home = 0 from rfl, four_on]; decide,
    by rw [show (#(four.members site.home)) = 4 by decide]; exact Refine.Moulin.Witness.committee_formed 0 (by omega), ⟨at4 2, m2, by decide, bad _ (by decide)⟩, fun r d hedge => ?_⟩
  intro X
  obtain ⟨y, w, u, s, b, e, hy, -, -⟩ := starts making_holds r d (suits wide) hedge (at4 1) (by decide)
  have dec := Byte.decode_encode _ ((short_task (X.hashOf "cohort" [chosen])).trans (Nat.pow_lt_pow_right (by decide) (by decide)))
  have c2 : part (encode (making site four (List.ofFn (X.hashOf "cohort" [chosen])))) 1 = [1] := by rw [Refine.Moulin.part, dec]; rfl
  have c1 : ¬ (({} : Bench four).procs 0 ≠ none ∨ at4 1 ∉ four.members site.home) := by
    rw [show site.home = 0 from rfl, four_on]; simp
  have no : ¬ Approved site (fun j => (KK.gen (other j)).1) chosen := fun h => bad (at4 2) (by decide) (h.2 _ m2)
  have h2 : chosen.take 2 = (site.header four).take 2 := by have := congrArg (List.take 2) (takes (at4 1)).2.1; simpa [List.take_take] using this
  have c3 : Approved site (fun j => (X.K.gen (apart j)).1) chosen := ⟨h2, (takes (at4 1)).2.2.2.2.1⟩
  have c4 : Approved site (keyAt (G := four) chosen) chosen := ⟨h2, fun _ _ => rfl⟩
  have tk := takes (at4 1)
  have t1 : site.Takes (fun j => (X.K.gen (apart j)).1) X.K (at4 1) chosen := tk
  have t2 : site.Takes (keyAt (G := four) chosen) X.K (at4 1) chosen := ⟨tk.1, tk.2.1, tk.2.2.1, tk.2.2.2.1, fun _ _ => rfl, tk.2.2.2.2.2⟩
  refine ⟨_, (y, w), u, short_task (X.hashOf "cohort" [chosen]), ?_, hy, ?_⟩
  · simp only [step] at e
    refine Eq.trans ?_ e
    unfold opens
    dsimp only
    rw [if_neg c1, if_neg c1]
    congr 1
    funext source
    rw [if_pos c2, if_pos c2, if_neg (not_not.2 c3), if_neg (not_not.2 c4)]
    congr 1
    funext o
    cases o with
    | none => dsimp only; rw [if_pos t1, if_pos t2]
    | some c => rfl
  · obtain ⟨_, _, source, _, _, -, -, e1, -⟩ := More.answers wide r d hedge
    unfold opens
    dsimp only
    rw [if_neg c1]
    unfold MoulinSealedBound.after
    rw [dif_pos ⟨_, e1⟩]
    beta_reduce
    exact (if_pos c2).trans (if_pos no)
theorem short_making (G : Setup) (T : Site) (K) (h : Suits T G K) (cx : Dig) : (encode (making T G (List.ofFn cx))).length < 2 ^ 60 := by
  have few := h.laid.card_le T.home
  refine (short_parts fun p m => ?_).trans_lt (by simp [making])
  simp only [making, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (rw [MoulinMajority.Sealed.OnBytes.counted_length, List.length_map, length_sort]; omega) | (simp; done) | decide +kernel
theorem copy_read (G : Setup) (T : Site) (X : Tables) (seeds : Party G → Dig) (i) (y : Bytes) (h : Suits T G X.K) (hi : i ∈ G.members T.home)
    (ap : Approved T (fun j => (X.K.gen (seeds j)).1) y) (hy : y.length < 2 ^ 60) (n : ¬ Set.InjOn (keyAt (G := G) y) (G.members T.home)) :
    letI := X.ext; committee.Committee.read (slice y) = .ok none := by
  let M : Machine G := ⟨T, X, fun x => x.law.support_nonempty.some, fun x => x.law.support_nonempty.some, seeds, i, 0, 0⟩
  obtain ⟨r, er, ⟨rfl, -⟩ | ⟨c, rfl, hc⟩⟩ := Machine.read_committee (M := M) h hi ap hy
  · exact er
  · exact absurd ((Machine.formed_iff (M := M) h).1 hc.2.1).2.2 n
def copied : Bytes := [3, 4, 97] ++ List.replicate 1568 1 ++ List.replicate 1568 1 ++ List.replicate 1568 2 ++ List.replicate 1568 3 ++ List.replicate 96 0
set_option maxRecDepth 100000 in
theorem copied_form : copied.take 3 = site.header four := by rw [Site.header, show site.home = 0 from rfl, four_on]; decide +kernel
theorem copied_met : Approved site (fun j => (KK.gen (apart j)).1) copied ∧ copied.length = 99 + 1568 * 4 ∧ keyAt copied (at4 0) = keyAt copied (at4 1) := by
  refine ⟨⟨by rw [Site.header, show site.home = 0 from rfl, four_on]; decide +kernel, fun j m => ?_⟩, by decide +kernel, by decide +kernel⟩
  have := (mem_sdiff.1 m).2
  fin_cases j
  · exact absurd (by decide) this
  all_goals decide +kernel
theorem after_congr {β γ γ' δ : Type} (r : Result β) (f : β → Option γ) (f' : β → Option γ') (g : γ → δ) (g' : γ' → δ) (h : ∀ x, (f x).map g = (f' x).map g') :
    (MoulinSealedBound.after r f).map g = (MoulinSealedBound.after r f').map g' := by
  unfold MoulinSealedBound.after
  split_ifs
  · exact h _
  · rfl
theorem any_bench {G : Setup} (T : Site) (X : Tables) (pk i seed hedge) (d : Bench G) (p task period u about) (h1 : part task 1 = [1]) (free : d.procs p = none) :
    (opens T X pk i seed hedge d p task period u about).map (·.1) = (opens T X pk i seed hedge {} 0 task period u about).map (·.1) := by
  unfold opens
  dsimp only
  by_cases c : i ∈ G.members T.home
  swap
  · rw [if_pos (.inr c), if_pos (.inr c)]; rfl
  have c1 : ¬ (d.procs p ≠ none ∨ i ∉ G.members T.home) := by simp [free, c]
  have c2 : ¬ ((none : Option (Seat G)) ≠ none ∨ i ∉ G.members T.home) := by simp [c]
  rw [if_neg c1]; erw [if_neg c2]
  refine after_congr _ _ _ _ _ fun source => ?_
  rw [if_pos h1, if_pos h1]
  by_cases a : ¬ Approved T pk about
  · rw [if_pos a, if_pos a]; rfl
  rw [if_neg a, if_neg a]
  refine after_congr _ _ _ _ _ fun o => ?_
  cases o with
  | none => dsimp only; split_ifs <;> rfl
  | some c =>
    refine after_congr _ _ _ _ _ fun z => ?_
    cases z with
    | Err => rfl
    | Ok z => dsimp only; split_ifs <;> rfl
theorem starts_any (G : Setup) (T : Site) (X : Tables) (h : Suits T G X.K) (seeds : Party G → Dig) (hedge j) (hj : j ∈ G.members T.home \ G.corrupt) (y : Bytes)
    (tk : T.Takes (fun j => (X.K.gen (seeds j)).1) X.K j y) (d : Bench G) (p period v) (free : d.procs p = none) :
    ∃ task w u, part task 1 = [1] ∧ Brief (G := G) (.inr (.open p task period v y)) ∧ step T X (fun j => (X.K.gen (seeds j)).1) j (seeds j) hedge d (.inr (.open p task period v y)) = some w ∧ w.1.word = .nonce u := by
  let M : Machine G := ⟨T, X, fun x => x.law.support_nonempty.some, fun x => x.law.support_nonempty.some, seeds, j, 0, hedge⟩
  have few := h.laid.card_le T.home
  have hy : y.length < 2 ^ 60 := by rw [tk.1]; omega
  have ht := short_making G T _ h (X.hashOf "cohort" [y])
  have mem : j ∈ G.members T.home := (mem_sdiff.1 hj).1
  have dec := Byte.decode_encode _ (ht.trans (Nat.pow_lt_pow_right (by decide) (by decide : 60 < 2037)))
  have h1 : part (encode (making T G (List.ofFn (X.hashOf "cohort" [y])))) 1 = [1] := by rw [Refine.Moulin.part, dec]; rfl
  obtain ⟨At, -, hO, -⟩ := making_holds G M h
  have kp : M.Keeps ⟨seeds j, M.pk, []⟩ := ⟨rfl, rfl, (mem_sdiff.1 hj).2⟩
  obtain ⟨w, e₁, e₂, -⟩ := hO ⟨seeds j, M.pk, []⟩ {} {} 0 _ period v y ht hy (by rw [Refine.Moulin.part, dec]; rfl) kp ⟨rfl, .nil, rfl, fun _ => .none⟩
  have ok : (MoulinMajority.Task.keygen T.home : MoulinMajority.Task G).Ok := ⟨subset_rfl, ⟨j, mem⟩, (Machine.sizes (M := M) h mem).2.1, trivial⟩
  rw [Machine.order_make (M := M) (cx := M.cx y) ht ⟨rfl, ((Machine.takes_iff (M := M) h hj).1 tk).1.labels h, tk, List.length_ofFn⟩,
    Machine.runs_make kp _ _ hy, if_pos ⟨⟨rfl, ok, mem_union_left _ mem⟩, rfl⟩] at e₂
  have q := any_bench T X (fun j => (X.K.gen (seeds j)).1) j (seeds j) hedge d p _ period v y h1 free
  have e₃ : opens T X (fun j => (X.K.gen (seeds j)).1) j (seeds j) hedge {} 0 (encode (making T G (List.ofFn (X.hashOf "cohort" [y])))) period v y = some w := e₁
  rw [e₃] at q
  obtain ⟨w', a, b⟩ := Option.map_eq_some_iff.1 q
  exact ⟨_, w', _, h1, ⟨ht, hy⟩, a, by rw [b]; exact congrArg (·.word) e₂⟩
def wholeRow : Bytes := [86, 128, 97].map (.ofNat 256) ++ ((List.range 128).flatMap (fun p => List.replicate 1568 (Fin.ofNat 256 p)) ++ List.replicate 96 0)
theorem wholeRow_key {p : ℕ} (hp : p < 128) : (wholeRow.drop (3 + 1568 * p)).take 1568 = List.replicate 1568 (.ofNat 256 p) := by
  have e := Refine.Moulin.Witness.committee_key (n := 128) (p := p) 0 hp
  have a : (Refine.Moulin.Witness.committeeBytes 128 0).drop 3 = wholeRow.drop 3 := by
    rw [Refine.Moulin.Witness.committeeBytes, wholeRow, List.append_assoc, List.append_assoc, List.drop_left' (i := 3) rfl, List.drop_left' (i := 3) rfl]; rfl
  rw [← List.drop_drop] at e ⊢
  rwa [a] at e
def seeds128 (j : Party big) : Dig := fun _ => if j.val < 42 then 200 else .ofNat 256 j.val
theorem keyAt_wholeRow (j : Party big) : keyAt wholeRow j = List.replicate 1568 (.ofNat 256 j.val) := wholeRow_key (p := j.val) j.2
theorem takes_row (i : Party big) : site.Takes (fun j => (KK.gen (seeds128 j)).1) KK i wholeRow := by
  have n : #(big.members site.home) = 128 := by rw [show site.home = 0 from rfl, big_on, card_univ, Fintype.card_fin]; rfl
  refine ⟨?_, ?_, fun k _ => by rw [keyAt_wholeRow]; exact List.length_replicate, fun a _ c _ u => ?_, fun k m => ?_, fun k _ => by rw [keyAt_wholeRow]; exact List.length_replicate⟩
  · rw [n]; simp only [wholeRow, List.length_append, List.length_flatMap, List.length_replicate, List.map_const', List.length_range, List.sum_replicate,
      smul_eq_mul, List.length_map, List.length_cons, List.length_nil]
  · rw [Site.header, n, wholeRow]; exact List.take_left' rfl
  · rw [keyAt_wholeRow, keyAt_wholeRow] at u
    have := congrArg Fin.val ((List.replicate_right_inj (by omega)).1 u)
    have a' : a.val < 128 := a.2; have b : c.val < 128 := c.2
    simp only [Fin.val_ofNat] at this
    exact Fin.ext (by omega)
  · have c : ¬ k.val < 42 := fun l => (mem_sdiff.1 m).2 (mem_filter.2 ⟨mem_univ _, l⟩)
    rw [keyAt_wholeRow]; show _ = List.replicate 1568 (seeds128 k 0); rw [seeds128, if_neg c]
theorem row_chosen (j : Party big) (h : j ∈ big.corrupt) : keyAt wholeRow j ≠ (KK.gen (seeds128 j)).1 := fun e => by
  have l : j.val < 42 := (mem_filter.1 h).2
  rw [keyAt_wholeRow, show (KK.gen (seeds128 j)).1 = List.replicate 1568 (seeds128 j 0) from rfl, seeds128, if_pos l] at e
  have := congrArg Fin.val ((List.replicate_right_inj (by omega)).1 e)
  simp only [Fin.val_ofNat] at this
  have z : (200 : Fin 256).val = 200 := rfl
  omega
end More
end Refine.MoulinSealedBound.Chosen
