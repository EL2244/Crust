import Refine.GyreHelpedBatch.Witness.KeyNames
/-! # Two helpers on dealings that are not well formed, up to the test of form -/
set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Refine.GyreHelpedBatch.Witness.Crew
open Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine _root_.GyreHelped.Engine.Witness
open Polynomial hiding ofFn
open List (ofFn)
open gyre_helped.wire (Abort)
open Pair (pair delivery)
open KeyJoin

/-- The points of a helper to which the holder's dealing g came, beside zero blinds. -/
def points (g : List Fq) : Key.Forms Fq 1 2 284 11 := ⟨fun _ e c => g.getD (Deal.formIndex [1] (e * 11 + c) .share) 0,
  fun l _ e c => g.getD (Deal.formIndex [1] (e * 11 + c) (.level l)) 0, 0, 0⟩
/-- A dealing with s in the share and t at the level of the first value, and zero elsewhere. -/
def spike (s t : Fq) : List Fq := s :: t :: List.replicate 6246 0
theorem flat_one (f : ℕ → Fq) {u} (h : u < 1 * 284 * 11) :
    Key.flat (fun (_ : Fin 1) (e : Fin 284) (c : Fin 11) => f (e * 11 + c)) u = f u := by
  have := flat_at (fun (_ : Fin 1) (e : Fin 284) (c : Fin 11) => f (e * 11 + c)) 0 ⟨u / 11, by omega⟩ ⟨u % 11, by omega⟩
  simp only [Fin.val_zero, zero_mul, zero_add, Nat.div_add_mod'] at this
  exact this
theorem spike_at (s t : Fq) {u} (h : u < 1 * 284 * 11) : Key.flat (points (spike s t)).key u = (if u = 0 then s else 0) ∧
    Key.flat ((points (spike s t)).keyAt 1) u = if u = 0 then t else 0 := by
  have z (n) : (List.replicate 6246 (0 : Fq)).getD n 0 = 0 := getD_zero (fun _ => List.eq_of_mem_replicate) n
  refine ⟨(flat_one (fun n => (spike s t).getD (Deal.formIndex [1] n .share) 0) h).trans ?_,
    (flat_one (fun n => (spike s t).getD (Deal.formIndex [1] n (.level 1)) 0) h).trans ?_⟩
  · rw [show Deal.formIndex [1] u .share = u * 2 from rfl]
    rcases u with _ | u
    · rfl
    · rw [if_neg (by omega), show (u + 1) * 2 = u * 2 + 1 + 1 by omega]; exact z _
  · rw [show Deal.formIndex [1] u (.level 1) = u * 2 + 1 from rfl]
    rcases u with _ | u
    · rfl
    · rw [if_neg (by omega), show (u + 1) * 2 + 1 = u * 2 + 1 + 1 + 1 by omega]; exact z _
theorem spike_comb (s t : Fq) (δ : Ext Fq) (k) : (points (spike s t)).shareComb δ k = δ k * s ∧ (points (spike s t)).levelComb 1 δ k = δ k * t := by
  have one : δ.pow 1 = δ := Ext.ev_injective (by simp)
  have sum (R : ℕ → Fq) (x) (h : ∀ u < 1 * 284 * 11, R u = if u = 0 then x else 0) : combine (∑ _a : Fin 2, (0 : Ext Fq)) R (1 * 284 * 11) δ k = δ k * x := by
    simp only [combine, Pi.add_apply, Finset.sum_apply, Ext.scale, Pi.zero_apply, sum_const_zero, zero_add, smul_eq_mul]
    rw [sum_eq_single 0 (fun u hu n => by rw [h u (mem_range.1 hu), if_neg n, mul_zero]) (by simp), h 0 (by omega), if_pos rfl, zero_add, one]
  exact ⟨sum _ _ fun u h => (spike_at s t h).1, sum _ _ fun u h => (spike_at s t h).2⟩
variable {τ γ ms} {a : Fin 2} {x : Party duo}
theorem forms_points {g} (h : ∀ p ≠ 2, ∀ u ∈ x.got p, u = 0) (hg : x.got 2 = g) : Party.forms (oracles τ γ ms) (mem a) x a = points g := by
  have e (p : Fin 2) (c f) : Deal.formTaken [(mem a).c.l] ((mem a).c.seeds p) ((mem a).c.helper p) ((mem a).values (oracles τ γ ms))
      (fun b => Party.stream (oracles τ γ ms) (mem a) x p b) a (x.got p) c f = 0 := formTaken_zero _ _ _ _ (h p (by omega)) c f
  have k (c f) : Deal.formTaken [(mem a).c.l] ((mem a).c.seeds 2) ((mem a).c.helper 2) ((mem a).values (oracles τ γ ms))
      (fun b => Party.stream (oracles τ γ ms) (mem a) x 2 b) a (x.got 2) c f = g.getD (Deal.formIndex [1] c f) 0 := by
    rw [Deal.formTaken, if_neg (by simp [Committee.helper]), if_neg (by simp [Committee.seeds, Deal.formSeeds, Deal.within]), hg]
    exact sub_zero _
  have i (i : Fin 1) : (mem a).c.holder i = 2 := by rw [Subsingleton.elim i 0]; rfl
  unfold Party.forms
  simp only [e, i, k]
  rfl
/-- A helper takes any dealing of the due length from the holder, beside zeros from the helpers. -/
theorem takes {O : Oracles} (hp : x.phase = .deals) {g : List Fq} (hg : g.length = 6248) : ∃ b, ∃ x' : Party duo,
    next O a x b = { x' with one := ((Helper.new _).round O (Party.first O (mem a) x' a) (Party.first O (mem a) x' a).task).2 } ∧
      x'.phase = .circuit ∧ x'.view = x.view ∧ x'.got 2 = g ∧ ∀ p ≠ 2, ∀ u ∈ x'.got p, u = 0 := by
  let n (p : Fin 3) := (Party.sent O (mem a) x p 0 a).length
  have n2 : n 2 = 6248 := by
    simp only [n, Party.sent, Deal.formSent]
    rw [if_neg (by simp [Committee.seeds, Deal.formSeeds, Deal.within, Committee.helper])]
    simp [List.length_flatMap, Deal.forms, Committee.count, Committee.IsHolder]
  let v : {x : Fin 3 → List Fq // ∀ p, (x p).length = n p} :=
    ⟨fun p => if p = 2 then g else List.replicate (n p) 0, fun p => by beta_reduce; split_ifs with c; exacts [c ▸ hg.trans n2.symm, List.length_replicate]⟩
  have small (p : Fin 3) (u : List Fq) (h : u.length = n p) : Small u := by
    have := count_le duo p
    rw [GyreHelped.Small, h]
    simp only [n, Party.sent, Deal.formSent]
    split_ifs <;> simp [List.length_flatMap, Deal.forms]
    omega
  have rd : read (fun x : {x : Fin 3 → List Fq // ∀ p, (x p).length = n p} => (ofFn fun p => wire (x.1 p)).flatten)
      (ofFn fun p => wire (v.1 p)).flatten = some v := read_enc fun u e => by
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil] at e
    obtain ⟨a₀, e⟩ := wire_append_inj (small _ _ (u.2 _)) (small _ _ (v.2 _)) e
    obtain ⟨a₁, e⟩ := wire_append_inj (small _ _ (u.2 _)) (small _ _ (v.2 _)) e
    obtain ⟨a₂, -⟩ := wire_append_inj (small _ _ (u.2 _)) (small _ _ (v.2 _)) e
    exact Subtype.ext (_root_.funext fun p => by fin_cases p; exacts [a₀, a₁, a₂])
  refine ⟨(ofFn fun p => wire (v.1 p)).flatten, { x with phase := .circuit, got := fun p => if h : p < 3 then v.1 ⟨p, h⟩ else [] }, ?_, rfl, rfl, rfl,
    fun p n u hu => ?_⟩
  · refine helps_next (.inl hp) (q := (?_, _)) ?_
    swap
    rw [Party.helps, hp]
    dsimp only
    erw [rd]
    simp only [Party.relay, Helper.round, Helper.new, if_true, Except.bind]
    rfl
  · dsimp only [v] at hu
    split_ifs at hu with c c'
    · exact (n (congrArg Fin.val c')).elim
    · exact List.eq_of_mem_replicate hu
    · cases hu
theorem mid_round {O : Oracles} {b x₁ r x'} (hp : x.phase = .middle) (e : Party.hear O (mem a) x a b = .ok x₁)
    (e' : Party.speak O (mem a) (Party.toss O (mem a) x₁ a) a = .ok (r, x')) : (Party.round O flat (mem a) x b).1 = .ok r := by
  have h : Party.helps O (mem a) x a b = .ok (r, x') := by rw [Party.helps, hp]; simp only [e, Except.bind, e']
  unfold Party.round
  simp only [hp, dif_pos (show (mem a).me < (mem a).c.M from a.2)]
  erw [h]
theorem got_stays {O K raw} {w : Member} {j : Fin w.c.M} (hj : j.val = w.me) {m l : List Bytes} (h : m <+: l) (p : Past1 (w.after O K raw m)) :
    (w.after O K raw l).forms O w j = (w.after O K raw m).forms O w j := by
  refine forms_eq ((later hj h).one p).2.2 ?_
  obtain ⟨Z, rfl⟩ := h
  induction Z using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton Z b ih =>
    have h := ((later (O := O) (K := K) (raw := raw) hj (List.prefix_append m Z)).one p).1
    have t := KeyJoin.turn (O := O) hj K (w.after O K raw (m ++ Z)) b
    rw [← ih, ← List.append_assoc, after_snoc']
    generalize w.after O K raw (m ++ Z) = y at h t
    generalize y.round O K w b = z at t
    cases t with
    | same | fails | two | finish | ends => rfl
    | early _ _ _ _ _ hp => rcases hp with hp | hp | hp <;> simp [Past1, Past2, Past3, hp] at h
    | deals _ _ hp | one _ hp | drawn _ _ _ hp => simp [Past1, Past2, Past3, hp] at h
    | middle r y₁ y' hp e s =>
      have s2 := (toss_still (O := O) (j := j) y₁).1.got.trans (hear_still e).got
      rcases spoken s with rfl | rfl <;> exact s2

/-- The run up to the first step between the batches, where helper a holds the points F a. -/
structure Reached (O : Oracles) (F : Fin 2 → Key.Forms Fq 1 2 284 11) (δ : Ext Fq) (o : Key.Out1 Fq) (rho : Rho) (pre : Fin 2 → List Bytes)
    (u : Fin 2 → Party duo) (m₁ : List Bytes) (d₁ : Bytes) : Prop where
  seed : (o.rho = fun b => ((rho b).val : Fq)) ∧ ∃ A, expand rho = some A
  us : ∀ a s (v : List Fq), v.length ≤ 2 ^ 26 → ∀ x : Party duo, Party.unsealed O (mem a) x a s v (sealMsg v) =
    .ok (fun _ => v, Party.absorb O (mem a) x ((ofFn fun _ : Fin 2 => v).flatMap three))
  hs : ∀ a (x : Party duo) v k, Party.node O (mem a) x a = .sealed v k → v.length ≤ 2 ^ 26 →
    Party.hear O (mem a) x a (sealMsg (v.map (·.1))) = .ok (sealedAs O (mem a) x v.length fun _ => v.map (·.1))
  dig : ∀ d b : Bytes, O.digest (label "keygen-common") [d, b] = enc (number d % 256 + 1)
  coin : ∀ p, (fun c : Fin 16 => O.values (label "form-coin") p c) = δ
  ends : ∀ a, crew.after O flat 0 a (pre a) = u a
  stands : ∀ a, Party.node O (mem a) (u a) a = tailC (mem a) a o (F a) 0 ∧ (u a).phase = .middle ∧ (u a).view = [] ∧ (u a).dg = ofFn (enc 1) ∧
    Party.forms O (mem a) (u a) a = F a
  early : ∀ a m b, m ++ [b] <+: pre a → let y := crew.after O flat 0 a m
    y.phase ≠ .middle ∧ (y.phase = .circuit → (y.one.round O (Party.first O (mem a) y a) b).2.stage = .passed →
      [y.dg, Party.taken O (mem a) y a b] = [ofFn (0 : Dig), d₁])
  one : (∀ a, (u a).one = (Party.first O (mem a) (u a) a).after O m₁) ∧ ¬ Clash (g := pair) O ∅ (fun a => Party.first O (mem a) (u a) a) fun _ => m₁
theorem reach (g : Fin 2 → List Fq) (hg : ∀ a, (g a).length = 6248) (δ : Ext Fq) :
    ∃ O o rho pre u m₁ d₁, Reached O (fun a => points (g a)) δ o rho pre u m₁ d₁ := by
  obtain ⟨rho, A', hA'⟩ := GyreHelped.Witness.expands
  obtain ⟨A, hA⟩ : ∃ A, expand rho = some A := ⟨_, by rw [GyreHelpedBatch.expand, hA']; rfl⟩
  obtain ⟨Ψ, hΨ⟩ := Key.generates.1
  obtain ⟨t₀, h₀⟩ := Key.premisesExist.2
  obtain ⟨o', ho⟩ := Option.ne_none_iff_exists'.1 h₀
  have run := (hΨ t₀ (0, 0, rho)).2.1
  rw [ho, show Key.clear (Ψ (t₀, 0, 0, rho)).1 = up ∘ Gyre.Circuit.nth (Ψ (t₀, 0, 0, rho)).1 from rfl] at run
  generalize Gyre.Circuit.nth (Ψ (t₀, 0, 0, rho)).1 = τ at run
  obtain ⟨o, hρ, uniq⟩ : ∃ o : Key.Out1 Fq, (o.rho = fun b => ((rho b).val : Fq)) ∧
      ∀ r : Option (Key.Out1 Fq), r.map (Key.Out1.map up) = (Key.circuit LinearMap.id (up ∘ τ)).run.2 → r = some o :=
    ⟨(o'.drawn (0, 0, rho)).map down, rfl, fun r e => by
      rw [run] at e
      obtain ⟨r', e₁, e₂⟩ := Option.map_eq_some_iff.1 e
      exact e₁.trans (congrArg some (congrArg (Key.Out1.map down) e₂))⟩
  obtain ⟨γ₁, -, g₁⟩ := pick (fun _ => ∅) (by simp) _ _ _ [.dealt, .taken] 0 (runs_first τ).tidy
  generalize hK₁ : inner τ keySizes (Key.circuit down) = K₁ at g₁
  let γ (m : ℕ) := if m = 7 then γ₁ else fun _ => δ
  let ms (_ : ℕ) := msgs γ₁ (List.replicate 32 7) K₁
  have n7 : number (List.replicate 32 7) % 256 = 7 := by decide
  have kid (a : Fin 2) : (mem a).run (oracles τ γ ms) = ofFn (0 : Dig) := rfl
  have dig (d b : Bytes) : (oracles τ γ ms).digest (label "keygen-common") [d, b] = enc (number d % 256 + 1) := by
    simp only [oracles, if_neg (show label "keygen-common" ≠ label "batch" by decide), if_neg (show label "keygen-common" ≠ label "common" by decide),
      if_true, List.getD_cons_zero]
  have coin (p) : (fun c : Fin 16 => (oracles τ γ ms).values (label "form-coin") p c) = δ := _root_.funext fun c => by
    simp only [oracles, if_neg (show label "form-coin" ≠ label "deal" by decide), if_neg (show label "form-coin" ≠ label "coin" by decide),
      if_neg (show label "form-coin" ≠ label "degree" by decide), if_true, γ, if_neg (show (0 : ℕ) ≠ 7 by decide), Fin.ofNat_val_eq_self]
  choose x₁ x₂ x₃ _ _ s₀ p₀ _ using fun a => opening (τ := τ) (γ := γ) (ms := ms) (a := a)
  have v₃ (a) : (x₃ a).view = [] := by
    have gd {y b y'} (h : next (oracles τ γ ms) a y b = y') (g : GyreHelpedBatch.Good (oracles τ γ ms) (mem a) a y) :
        GyreHelpedBatch.Good (oracles τ γ ms) (mem a) a y' := h ▸ round_good (w := mem a) flat rfl b g
    have := gd (s₀ a).2.2.1 (gd (s₀ a).2.1 (gd (s₀ a).1 rfl))
    unfold GyreHelpedBatch.Good at this
    rwa [(p₀ a).2.2] at this
  choose b₀ x₄ s₄ p₄ v₄ z₄ using fun a => takes (O := oracles τ γ ms) (a := a) (p₀ a).2.2 (hg a)
  simp only [v₃] at v₄
  obtain ⟨y₁, t₁, q₁, ⟨r, hr, d₁⟩, f₁, -⟩ := batch_run (τ := τ) (γ := γ) (ms := ms) (w := fun a => Party.first (oracles τ γ ms) (mem a) (x₄ a) a)
    (T := List.replicate 32 7) (bad := fun _ => ∅) (z := keySizes) (c := Key.circuit down)
    (fun a => ⟨rfl, kid a, rfl, rfl, congrArg Key.circuit (at_down _)⟩) (runs_first τ) rfl (by rw [n7, hK₁]; rfl) (by rw [n7, hK₁]; exact g₁)
  obtain rfl := uniq r hr
  rw [n7] at t₁ f₁
  have us (a s v hv) (x : Party duo) := unsealed_same (τ := τ) (γ := γ) (ms := ms) (a := a) (x := x) s v hv
  have hs (a) (x : Party duo) (v k) := heard_sealed (τ := τ) (γ := γ) (ms := ms) (a := a) (x := x) (v := v) (k := k)
  have fz (a) (x : Party duo) := forms_points (τ := τ) (γ := γ) (ms := ms) (a := a) (x := x) (g := g a)
  generalize hO : oracles τ γ ms = O at *
  obtain ⟨u₁, e₁, t₁'⟩ := Trail.tail (k := nonces :: delivery :: say γ₁ false K₁) t₁ fun _ => hO ▸ rfl
  let u (a : Fin 2) : Party duo := Party.absorb O (mem a) { x₄ a with phase := .middle, one := y₁ } y₁.dg
  have du (a) : Party.drawn O (mem a) (u a) a = some o := by rw [Party.drawn]; erw [d₁ a]
  have fu (a) := fz a (u a) (z₄ a).2 (z₄ a).1
  have nu (a) : Party.node O (mem a) (u a) a = tailC (mem a) a o (points (g a)) 0 := by
    rw [Party.node, rest_some O (mem a) a (u a) (du a), show (u a).view = [] from v₄ a, fu]; rfl
  have w₁ := feed (z := u) t₁' (by simp) q₁ (fun a x => { x₄ a with one := x }) (fun a _ => by simp [p₄ a])
    (fun a x b r x' e c => helps_next (.inr (.inl (p₄ a))) (q := (r, _)) (by
      rw [Party.helps]; simp only [p₄ a, Party.relay]; erw [e]; simp only [Except.bind, if_neg c]))
    fun a x b r e => helps_next (.inr (.inl (p₄ a))) (q := (19 :: wire (((ofFn o.coins).map (·, 0)).map (·.1)), _)) (by
      rw [Party.helps]; simp only [p₄ a, Party.relay]; erw [e]; simp only [Except.bind, if_pos q₁]
      exact (by rw [Party.speak]; simp only [nu, tailC] :
        Party.speak O (mem a) (u a) a = .ok (19 :: wire (((ofFn o.coins).map (·, 0)).map (·.1)), u a)))
  have w₀ := Walk.cons (fun a => (s₀ a).1) (safe_phase fun _ => nofun) <| .cons (fun a => (s₀ a).2.1) (safe_phase fun a => by simp [(p₀ a).1]) <|
    .cons (fun a => (s₀ a).2.2.1) (safe_phase fun a => by simp [(p₀ a).2.1]) <|
    .cons (fun a => by rw [s₄ a, e₁]) (safe_phase fun a => by simp [(p₀ a).2.2]) w₁
  obtain ⟨pre, hpre⟩ : ∃ pre : Fin 2 → List Bytes, ∀ a, (mem a).after O flat 0 (pre a) = u a := ⟨_, w₀.ends⟩
  clear w₀ w₁
  have pu (a) : (u a).phase = .middle ∧ (u a).view = [] ∧ (u a).one = y₁ := ⟨rfl, v₄ a, rfl⟩
  have ef : (fun a => Party.first O (mem a) (u a) a) = fun a => Party.first O (mem a) (x₄ a) a := _root_.funext fun a => first_eq (w := mem a) rfl
  clear_value u
  have split (a) : ∃ p c, pre a = p ++ [c] := by
    rcases List.eq_nil_or_concat' (pre a) with e | e
    · have := (pu a).1; rw [← hpre, e] at this; cases this
    · exact e
  choose p c ep using split
  have last (a) := first_middle (KeyJoin.turn (O := O) (w := mem a) (j := a) rfl flat ((mem a).after O flat 0 (p a)) (c a))
    (by rw [← after_snoc', ← ep, hpre]; exact (pu a).1) (by rw [← after_snoc', ← ep, hpre]; exact (pu a).2.1)
  simp only [← after_snoc', ← ep, hpre, (pu _).2.2] at last
  have dp (a) : ((mem a).after O flat 0 (p a)).dg = ofFn (0 : Dig) := ((chained (O := O) (K := flat) (raw := 0) (u := crew) (Ch := ∅) (l := pre)
    (notMem_empty a) _ (ep a ▸ List.prefix_append ..)).1 (.inr (last a).1)).trans (kid a)
  have gu (a) : (u a).dg = ofFn (enc 1) := by
    obtain ⟨n, h⟩ := (chained (O := O) (K := flat) (raw := 0) (u := crew) (Ch := ∅) (l := pre) (notMem_empty a) (pre a) List.prefix_rfl).2
      ((congrArg Party.phase (hpre a)).trans (pu a).1)
    rw [show crew.after O flat 0 a (pre a) = u a from hpre a, (pu a).2.1] at h
    generalize (u a).dg = g at h
    generalize hv : ([] : List (Input 1)) = V at h
    cases h with
    | start => rw [nextKey, dig]; erw [kid a]; rfl
    | coins | echoed | form | rho => simp at hv
  have lt {a k} (q : k <+: p a) (h : Past1 ((mem a).after O flat 0 k)) : False := by
    have := ((later (O := O) (K := flat) (raw := 0) (w := mem a) (j := a) rfl q).one h).1
    simp [Past1, Past2, Past3, (last a).1] at this
  refine ⟨O, o, rho, pre, u, ms 7, y₁.dg, ⟨hρ, A, hA⟩, us, hs, dig, coin, hpre, fun a => ⟨nu a, (pu a).1, (pu a).2.1, gu a, fu a⟩, fun a m b e => ?_,
    fun a => ((pu a).2.2.trans (t₁.all a)).trans (congrArg (Part.after O · _) (congrFun ef a).symm), by rw [ef]; exact f₁.2.2⟩
  rw [ep] at e
  rcases List.prefix_concat_iff.1 e with e | e
  · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
    obtain rfl := List.singleton_injective e'
    refine ⟨fun ph => lt List.prefix_rfl (.inl ph), fun ph _ => ?_⟩
    rw [Party.taken, if_pos ph]
    exact congrArg₂ (fun a b => [a, b]) (dp a) (congrArg Helper.dg (last a).2.1)
  · exact ⟨fun ph => lt ((List.prefix_append ..).trans e) (.inl ph),
      fun ph ps => (lt e (after_snoc' (w := mem a) m ▸ pass_leaves (K := flat) (w := mem a) rfl ph ps)).elim⟩
variable {O : Oracles} {F δ o rho pre u m₁ d₁} (R : Reached O F δ o rho pre u m₁ d₁) (s : Fin 2 → List Bytes)
include R
theorem Reached.past (a) : Past1 ((mem a).after O flat 0 (pre a)) := .inl ((congrArg Party.phase (R.ends a)).trans (R.stands a).2.1)
/-- Each helper holds its points at each step between the batches. -/
theorem Reached.holds (a m) (hm : m <+: pre a ++ s a) (ph : (crew.after O flat 0 a m).phase = .middle) :
    (crew.after O flat 0 a m).forms O (crew.member a) a = F a := by
  have at_pre : (crew.after O flat 0 a (pre a)).forms O (crew.member a) a = F a := by rw [R.ends]; exact (R.stands a).2.2.2.2
  rcases List.prefix_or_prefix_of_prefix hm (List.prefix_append ..) with ⟨_ | ⟨b, Z⟩, e⟩ | e
  · rwa [show m = pre a by simpa using e]
  · exact ((R.early a m b ⟨Z, by simpa using e⟩).1 ph).elim
  · exact (got_stays (w := mem a) rfl e (R.past a)).trans at_pre
/-- The digests do not clash if the input at each count is one and the same. -/
theorem Reached.apart (X : ℕ → Bytes) (h : ∀ a U b, U ++ [b] <+: s a → let y := crew.after O flat 0 a (pre a ++ U)
    y.phase = .middle → ∃ k, 0 < k ∧ k < 9 ∧ y.dg = ofFn (enc k) ∧ Party.taken O (mem a) y a b = X k) :
    Apart O flat 0 crew ∅ (fun a => pre a ++ s a) fun _ => m₁ := by
  have kinds {x} (hx : Extends O flat 0 crew ∅ (fun a => pre a ++ s a) x) : ∃ k < 9, O.digest (label "keygen-common") x = enc (k + 1) ∧
      x = if k = 0 then [ofFn (0 : Dig), d₁] else [ofFn (enc k), X k] := by
    obtain ⟨a, -, m, b, hm, ph, rfl⟩ := hx
    rcases snoc_prefix hm with e | ⟨U, rfl, e⟩ <;> rcases ph with ph | ⟨ph, ps⟩
    · exact ((R.early a m b e).1 ph).elim
    · have q := (R.early a m b e).2 ph ps
      exact ⟨0, by omega, (congrArg _ q).trans (R.dig ..), q⟩
    · obtain ⟨k, k0, k9, e₁, e₂⟩ := h a U b e ph
      refine ⟨k, k9, (R.dig ..).trans ?_, by rw [if_neg k0.ne']; exact congrArg₂ (fun a b => [a, b]) e₁ e₂⟩
      rw [e₁, number_enc (by omega), Nat.mod_eq_of_lt (by omega)]
    · have := ((later (O := O) (K := flat) (raw := 0) (w := mem a) (j := a) rfl (List.prefix_append (pre a) U)).one (R.past a)).1
      rcases this with h | h | h | h | h <;> cases ph.symm.trans h
  have kept (a) := ((later (O := O) (K := flat) (raw := 0) (w := mem a) (j := a) rfl (List.prefix_append (pre a) (s a))).one (R.past a)).2
  have ef : (fun a => Party.first O (mem a) (crew.after O flat 0 a (pre a ++ s a)) a) = fun a => Party.first O (mem a) (u a) a :=
    _root_.funext fun a => first_eq (w := mem a) ((kept a).2.trans (congrArg Party.runKey (R.ends a)))
  refine ⟨fun x x' h h' e => ?_, fun a _ => ?_, by erw [ef]; exact R.one.2⟩
  · obtain ⟨k, k9, d, rfl⟩ := kinds h
    obtain ⟨k', k9', d', rfl⟩ := kinds h'
    have := congrArg (number <| ofFn ·) (d.symm.trans (e.trans d'))
    simp only [number_enc (show k + 1 < 2 ^ 32 by omega), number_enc (show k' + 1 < 2 ^ 32 by omega)] at this
    rw [show k = k' by omega]
  · exact (((kept a).1.trans (congrArg Party.one (R.ends a))).trans (R.one.1 a)).trans (congrArg (Part.after O · _) (congrFun ef a).symm)
theorem Reached.step (x : Party duo) {k : ℕ} (hk : k < 9) (h : x.dg = ofFn (enc k)) (b) : (Party.absorb O (mem a) x b).dg = ofFn (enc (k + 1)) := by
  show ofFn (O.digest _ [x.dg, b]) = _
  rw [R.dig, h, number_enc (by omega), Nat.mod_eq_of_lt (by omega)]
/-- The lists of the coin and the echo, after which a helper sends its list of the test of form. -/
theorem Reached.echoes (a) : ∃ y₂ y₃ : Party duo, crew.after O flat 0 a (pre a ++ [listMsg (ofFn o.coins)]) = y₂ ∧
    crew.after O flat 0 a (pre a ++ [listMsg (ofFn o.coins), sealMsg []]) = y₃ ∧
    (Party.node O (mem a) y₂ a = .echo (tailF (mem a) a o (F a) 0 δ) ∧ y₂.phase = .middle ∧ y₂.dg = ofFn (enc 2)) ∧
    (Party.node O (mem a) y₃ a = tailF (mem a) a o (F a) 0 δ ∧ y₃.phase = .middle ∧ y₃.dg = ofFn (enc 3)) ∧ Party.seals (mem a) y₃ = 0 ∧
    (∀ δ', .coin δ' ∈ y₃.view ↔ δ' = δ) ∧ (Party.round O flat (mem a) y₂ (sealMsg [])).1 = .ok (19 :: wire ((formList (mem a) (F a) δ).map (·.1))) := by
  obtain ⟨nu, pu, vu, gu, -⟩ := R.stands a
  obtain ⟨v₁, hv₁⟩ : ∃ v : List (Fq × ℕ), v = (ofFn o.coins).map (·, 0) := ⟨_, rfl⟩
  have back : v₁.map (·.1) = ofFn o.coins := by rw [hv₁, List.map_map]; exact List.map_id _
  generalize hb₁ : listMsg (ofFn o.coins) = b₁
  let y₁ : Party duo := Party.after (mem a) (Party.absorb O (mem a) (u a) b₁) [.listed (consts v₁)]
  let y₂ : Party duo := Party.after (mem a) y₁ [.coin δ]
  let y₃ : Party duo := Party.after (mem a) (Party.absorb O (mem a) y₂ []) [.echoed]
  have n₁ : Party.node O (mem a) y₁ a = .coin .form fun δ => .echo (tailF (mem a) a o (F a) 0 δ) := by
    rw [show Party.node O (mem a) y₁ a = _ from node_absorb (w := mem a) (u a) _ _, nu, tailC, hv₁, Plan.after_list_listed, if_pos (consts_length _)]
  obtain ⟨k₁, n₀⟩ : ∃ k, Party.node O (mem a) (u a) a = .list v₁ k := ⟨_, by rw [nu, hv₁]; rfl⟩
  have t₁ : Party.toss O (mem a) y₁ a = y₂ := by
    unfold Party.toss
    rw [n₁, show Party.view y₁ = (u a).view ++ [_] from rfl, List.getLast?_concat]
    simp only [R.coin]
    rfl
  have n₂ : Party.node O (mem a) y₂ a = .echo (tailF (mem a) a o (F a) 0 δ) := (node_next (w := mem a) y₁ y₁.dg _).trans (by rw [n₁]; rfl)
  have n₃ : Party.node O (mem a) y₃ a = tailF (mem a) a o (F a) 0 δ := (node_absorb (w := mem a) y₂ _ _).trans (by rw [n₂]; rfl)
  obtain ⟨k₃, n₃'⟩ : ∃ k, Party.node O (mem a) y₃ a = .list (formList (mem a) (F a) δ) k := ⟨_, n₃⟩
  have d₂ : y₂.dg = ofFn (enc 2) := R.step (a := a) (u a) (k := 1) (by omega) gu b₁
  have d₃ : y₃.dg = ofFn (enc 3) := R.step (a := a) y₂ (k := 2) (by omega) d₂ []
  have h₁ : Party.hear O (mem a) (u a) a b₁ = .ok y₁ := by
    have := heard_list n₀ (by rw [hv₁]; simp)
    rwa [back, hb₁] at this
  have h₂ : Party.hear O (mem a) y₂ a (sealMsg []) = .ok y₃ := by rw [Party.hear, n₂]; simp only [R.us a 4 [] (by simp), Except.map]; rfl
  have ph : y₂.phase = .middle ∧ y₃.phase = .middle := by simp only [y₃, y₂, y₁, Party.after, Party.absorb, pu, and_self]
  have s₃ : Party.seals (mem a) y₃ = 0 := by simp [Party.seals, y₃, y₂, y₁, Party.after, Party.absorb, vu]
  have cv (δ') : .coin δ' ∈ y₃.view ↔ δ' = δ := by simp [y₃, y₂, y₁, Party.after, Party.absorb, vu]
  clear_value y₃ y₂ y₁
  have e₃ : Party.speak O (mem a) (Party.toss O (mem a) y₃ a) a = .ok (19 :: wire ((formList (mem a) (F a) δ).map (·.1)), y₃) := by
    rw [toss_same (w := mem a) (fun _ _ e => by cases n₃'.symm.trans e), Party.speak]; simp only [n₃']
  have a₂ : crew.after O flat 0 a (pre a ++ [b₁]) = y₂ := (after_snoc' (w := mem a) _).trans
    ((congrArg (next O a · _) (R.ends a)).trans (mid_next pu h₁ (by rw [t₁, Party.speak]; simp only [n₂]; rfl)))
  refine ⟨y₂, y₃, a₂, ?_, ⟨n₂, ph.1, d₂⟩, ⟨n₃, ph.2, d₃⟩, s₃, cv, mid_round ph.1 h₂ e₃⟩
  rw [List.append_cons]
  exact (after_snoc' (w := mem a) _).trans ((congrArg (next O a · _) a₂).trans (mid_next ph.1 h₂ e₃))
/-- On copies of its own lists a helper whose share and level agree passes the test of form and takes the lists of rho. -/
theorem Reached.passes (a) {y₃ : Party duo} (n₃ : Party.node O (mem a) y₃ a = tailF (mem a) a o (F a) 0 δ) (p₃ : y₃.phase = .middle)
    (d₃ : y₃.dg = ofFn (enc 3)) (s₃ : Party.seals (mem a) y₃ = 0) (hF : ∀ k, (F a).levelComb 1 δ k = (F a).shareComb δ k) :
    ∃ (b₃ : Bytes) (y₄ y₅ : Party duo), next O a y₃ b₃ = y₄ ∧ next O a y₄ (sealMsg (ofFn o.rho)) = y₅ ∧
      (Party.node O (mem a) y₄ a = tailR (mem a) a o (F a) 0 ∧ y₄.dg = ofFn (enc 4)) ∧ Party.Waits O (mem a) y₅ a 1 ∧
      ∀ δ', .coin δ' ∈ y₅.view → .coin δ' ∈ y₃.view := by
  obtain ⟨hρ, A, hA⟩ := R.seed
  obtain ⟨v₃, hv₃⟩ : ∃ v, v = formList (mem a) (F a) δ := ⟨_, rfl⟩
  obtain ⟨v₄, hv₄⟩ : ∃ v : List (Fq × ℕ), v = (ofFn o.rho).map (·, 0) := ⟨_, rfl⟩
  have back : v₄.map (·.1) = ofFn o.rho := by rw [hv₄, List.map_map]; exact List.map_id _
  have l₃ : v₃.length = 32 := by rw [hv₃, (formList_get _ _ _ 0).2.2]
  obtain ⟨b₃, hb₃⟩ : ∃ b, b = listMsg (v₃.map (·.1)) := ⟨_, rfl⟩
  let y₄ : Party duo := Party.after (mem a) (Party.absorb O (mem a) y₃ b₃) [.listed (consts v₃)]
  let y₅ : Party duo := sealedAs O (mem a) y₄ v₄.length fun _ => v₄.map (·.1)
  obtain ⟨k₃, n₃'⟩ : ∃ k, Party.node O (mem a) y₃ a = .list v₃ k := ⟨_, by rw [n₃, hv₃]; rfl⟩
  have n₄ : Party.node O (mem a) y₄ a = tailR (mem a) a o (F a) 0 := by
    rw [show Party.node O (mem a) y₄ a = _ from node_absorb (w := mem a) y₃ _ _, n₃, tailF, Plan.after_list_listed,
      if_pos (by rw [consts_length, hv₃]; rfl), if_pos]
    intro e he i hi t _
    obtain rfl : i = 0 := by simpa using hi
    obtain ⟨g₁, g₂, -⟩ := hv₃ ▸ formList_get (mem a) (F a) δ ⟨e, he⟩
    rw [consts_get _ (by omega), consts_get _ (by omega), ← List.getD_eq_getElem _ (0, 0), ← List.getD_eq_getElem _ (0, 0), g₁]
    exact (congrArg Prod.fst g₂).trans (hF _)
  obtain ⟨k₄, n₄'⟩ : ∃ k, Party.node O (mem a) y₄ a = .sealed v₄ k := ⟨_, by rw [n₄, hv₄]; rfl⟩
  obtain ⟨p₄, s₄, -⟩ : y₄.phase = .middle ∧ Party.seals (mem a) y₄ = 0 ∧ Keeps y₃ y₄ := listed_keeps ⟨p₃, s₃, rfl, rfl, rfl⟩ _ _
  have er : Key.rhoOf (Key.atZero 32 (consts v₄)) = rho := by rw [hv₄, at_consts, hρ]; exact Key.generates.2.1 (0, 0, rho)
  have n₅ : Party.node O (mem a) y₅ a = tailT (mem a) a o (F a) 0 rho := by
    rw [show Party.node O (mem a) y₅ a = _ from sealedAs_node (w := mem a) _ _, n₄, tailR, Plan.after_sealed_sealed,
      if_pos (by rw [polys_length, hv₄])]
    refine (if_pos fun b => ?_).trans (congrArg _ er)
    refine (congrArg (fun f : Fin 32 → Fq => (f b).val) (show Key.atZero 32 (consts v₄) = o.rho by rw [hv₄, at_consts])).trans_lt ?_
    rw [hρ, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (rho b).2
  obtain ⟨-, k2, k3, -⟩ := sealed_keeps (O := O) (a := a) (x := y₃) (y := y₄) v₄.length fun _ => v₄.map (·.1)
  have e₅ : y₅ = { Party.after (mem a) (Party.absorb O (mem a) y₄ ((ofFn fun _ : Fin 2 => v₄.map (·.1)).flatMap three)) [.sealed (consts v₄)] with
      rho := Key.rhoOf (Key.atZero 32 (consts v₄)) } := if_pos s₄
  have d₄ : y₄.dg = ofFn (enc 4) := R.step (a := a) y₃ (k := 3) (by omega) d₃ b₃
  have h₃ := heard_list n₃' (by omega)
  have h₄ : Party.hear O (mem a) y₄ a _ = .ok y₅ := R.hs a _ _ _ n₄' (by rw [hv₄]; simp)
  rw [← hb₃] at h₃
  rw [back] at h₄
  have p₅ : y₅.phase = .middle := k2.trans p₄
  have r₅ : Party.seals (mem a) y₅ = 1 ∧ y₅.rho = rho := ⟨(k3 s₄).1, (k3 s₄).2.trans er⟩
  have cv (δ') (h : .coin δ' ∈ y₅.view) : .coin δ' ∈ y₃.view := by
    rw [e₅] at h
    simpa [y₄, Party.after, Party.absorb] using h
  replace h₃ : Party.hear O (mem a) y₃ a b₃ = .ok y₄ := h₃
  clear k2 k3 e₅
  clear_value y₅ y₄
  obtain ⟨v, k, n⟩ : ∃ v k, Party.node O (mem a) y₅ a = .sealed v k := ⟨_, _, n₅⟩
  exact ⟨b₃, y₄, y₅,
    mid_next p₃ h₃ (by rw [toss_same (w := mem a) (fun _ _ e => by cases n₄'.symm.trans e), Party.speak]; simp only [n₄', s₄]; rfl),
    mid_next p₄ h₄ (by
      rw [toss_same (w := mem a) (fun _ _ e => by cases n.symm.trans e), Party.speak]
      simp only [n]
      rw [if_neg (by rw [r₅.2, hA]; simp)]),
    ⟨n₄, d₄⟩, ⟨p₅, by rw [n]; exact r₅.1.symm⟩, cv⟩
end Refine.GyreHelpedBatch.Witness.Crew
