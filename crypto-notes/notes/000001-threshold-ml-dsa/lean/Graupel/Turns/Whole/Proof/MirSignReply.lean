import Graupel.Turns.Whole.Proof.MirSignClose
open Common Common.Hop Graupel.Proof
/-! Graupel with tokens: step R4 keeps the relation. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
variable {α β γ : Type} {w w' : Under E Z C} {l : Seen E}

section
variable {s : State E} {r : ℕ} {t rid view live a x}
theorem step_reply (h : s.run r = .locked t rid view live) : step Z s r (.reply a x) =
    if ¬ s.Alive rid then pure (.refused, s) else (live a).elim (pure (.refused, s)) fun k =>
      if x.length = places #t.signers then
        if Accepted #t.signers (fun i => x.getD i 0) k.2 then
          (fun z => (.response _ z, s.put r (.locked t rid view (update live a none)))) <$>
            shareResponse Z s.secrets t.signers s.s1 view a k.1
        else pure (.failed, s.put r (.locked t rid view (update live a none)))
      else pure (.dropped, (s.put r .idle).store rid .dropped) := by
  simp only [step, h]; cases live a <;> rfl
theorem thin_reply (g) (h : s.run r = .locked t rid view live) : thin (Z := Z) (C := C) F s g r (.reply a x) =
    if ¬ s.Alive rid then pure (.refused, s, g) else (live a).elim (pure (.refused, s, g)) fun k =>
      if x.length = places #t.signers then
        (fun z => (z.join.elim .failed fun z => .response (guard Z.exact #t.signers) fun i => z (guard Z.exact #t.signers) i +
          if Z.exact then ((scale k.1.2.2 (weight t.signers s.secrets.id • s.s1) i).val : ℕ) else 0,
          s.put r (.locked t rid view (update live a none)), g)) <$> wide (.respond (g.batch rid) a fun i => x.getD i 0)
      else pure (.dropped, (s.put r .idle).store rid .dropped, g) := by
  simp only [thin, h]; cases live a <;> rfl
end
theorem avg_response (n : ℕ) (a : Attempt) (Y : (Fin (5 * 256) → ℤ) → ℝ≥0∞) (i s x) :
    avg (PrfInput.dist (.coins i s .responseNoise x)) (fun u => Y fun j => Noise.flood.value (u j)) =
      avg (Up.Tokens.Draws.dist (n, a, .noise .response (5 * 256))) Y := Graupel.Mirror.avg_response n a Y i s x
theorem scale_add (c : Challenge) (u v : Vec 5 Fq) : scale c (u + v) = scale c u + scale c v := funext fun _ => by
  simp only [scale, ringMul, Pi.add_apply, mul_add, sum_add_distrib]
theorem cast_add {m n : ℕ} [NeZero m] (h : n = m) (a b : ZMod m) :
    (((a + b).val : ℕ) : ZMod n) = (a.val : ℕ) + (b.val : ℕ) := by subst h; simp
/-- With no guard, the values modulo q add up. -/
theorem exact_sum {g : Fin 9} (hg : g = 0) (y u : Vec 5 Fq) (i) :
    ((((y + u) i).val : ℕ) : ZMod (q * 2 ^ g.val)) = raisedAt 0 y g i + ((u i).val : ℕ) := by
  subst hg
  rw [raisedAt, Pi.single_eq_same, Fin.val_zero, pow_zero, one_mul]
  exact cast_add (mul_one _) _ _
theorem exact_all {g : Fin 9} (y a b : Responses) (u : ZMod (q * 2 ^ g.val)) (j) :
    y g j + u + (a g + b g) j = (y + a + b) g j + u := by
  simp only [Pi.add_apply]; abel
theorem noisy_all {g : Fin 9} (y : Vec 5 Fq) (z : Vec 5 ℤ) (a b : Responses) (j) {c : ℤ} (h : c = z j) :
    ((2 ^ g.val * (y j).val : ℕ) : ZMod (q * 2 ^ g.val)) + c + (a g + b g) j =
      (raisedAt g y + fineAt g z + a + b) g j + (0 : ℕ) := by
  simp only [raisedAt, fineAt, Pi.add_apply, Pi.single_eq_same, h, Nat.cast_zero, add_zero, add_assoc]
namespace Ground
variable {G : Ground F Z C} {p : Secrets}

set_option maxRecDepth 20000 in
/-- The share of z, once the token has come back. -/
theorem respond_round {i : Party} {t : Task} {n : ℕ} {a : Attempt} {k : Kept E} {o : Pick} {W x ls tk s1} {y : ℕ → ZMod 128}
    {A : Attempt → Prop} (hi : i ∉ C) (wave : G.Waved l i t (W.rid (links F Z C)) W)
    (seeds : hashed F Z C (W.seedsIn (links F Z C) x) ∈ l) (told : hashed F Z C (W.toldIn (links F Z C) x ls) ∈ l) (ok : A a)
    (try' : w.mem.tries n a = .locked (G.attempt i t n a k.block) W x o ls) (tok : G.Tokened w i t n a k tk)
    (yes : Accepted #t.signers (fun j => y j) tk) (share : Z.exact → s1 = away C i • modq G.keys.k.s.1 + G.offset i) :
    G.Sim (G.secrets i) (shareResponse Z (G.secrets i) t.signers s1 ((links F Z C).hash (W.toldIn (links F Z C) x ls)) a (k, o))
      (wide (.respond n a y)) l w fun z l₁ z' u => G.Within w n (fun j => j = a ∧ A a) l₁ u ∧ ∃ v, z' = some (some v) ∧
        z = fun j => v (guard Z.exact #t.signers) j + if Z.exact then ((scale o.2 (weight t.signers i • G.offset i) j).val : ℕ) else 0 := by
  obtain ⟨⟨d₀, old₀, hy⟩, tok, free⟩ := tok
  obtain ⟨B, reply, tries, signers, mu⟩ := W
  obtain ⟨L, coin, hB⟩ := wave.2.1.1
  obtain rfl : B = G.batch t L coin := hB
  set W : Wide.Tokens.Content (setup E Z C) := ⟨G.batch t L coin, reply, tries, signers, mu⟩ with hW
  let at' := G.attempt i t n a k.block
  let z := at'.onZ G.low.T W x o ls
  have fit {h l₁} (sub : l ⊆ l₁) (mem : hashed F Z C h ∈ l₁) (batch : z.batch = W.toFixed)
      (e : z.hashed (links F Z C) = .task W.task :: W.sidIn (links F Z C) :: W.ridIn (links F Z C) :: h ::
        W.toldIn (links F Z C) x ls :: W.chain (links F Z C) x) : ∀ v ∈ z :: w.inputs, v ∈ w.inputs ∨ G.Fit l₁ v := fun v m => by
    rcases List.mem_cons.1 m with rfl | m
    swap; · exact .inl m
    refine .inr ((wave.mono sub).fit batch fun v m => ?_)
    simp only [e, Wide.Tokens.Content.chain, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr (.inr (.inr mem)))),
      .inr (.inr (.inr (.inr (.inr (sub told))))), .inr (.inr (.inr (.inl rfl))), .inr (.inr (.inr (.inr (.inl rfl)))),
      .inr (.inr (.inr (.inr (.inr (sub seeds)))))]
  unfold shareResponse
  dsimp only
  by_cases form : Z.exact = true
  · have hz : z = .exact W x ls a := if_pos form
    have hg : guard Z.exact #t.signers = 0 := if_pos form
    rw [if_pos form]
    refine .named fun _ X Y _ e => ?_
    rw [val_wide, Low.val_exact (a := at') (c := W) try' tok yes form old₀, val_map]
    refine (val_yields (gives_padResponse hi wave.1 _ _ z (by rw [hz]; rfl) (by rw [hz, hg]; rfl) _ _)).trans_le
      (e _ _ _ _ ⟨.still ok rfl (fun _ _ _ _ => rfl) rfl (fit (h := W.weightsIn) (List.subset_cons_self ..) (List.mem_cons_self ..)
        (by rw [hz]; rfl) (by rw [hz]; rfl)), _, rfl, funext fun j => ?_⟩)
    have name : z.name (links F Z C) = nameOf (.z (guard Z.exact #t.signers)) ⟨(links F Z C).hash (W.toldIn (links F Z C) x ls), a,
      F.hash (.inr (.weights (t.signers.sort.map (weight t.signers))))⟩ := by rw [hz, hg]; rfl
    rw [if_pos form, share form, smul_add, scale_add, ← add_assoc, exact_sum hg, ← mul_smul, hy, ← name]
    exact exact_all ..
  · have hz : z = .z W x ls a ((setup E Z C).ctZ G.low.T o.2) := if_neg form
    have hg : guard false #t.signers = guard Z.exact #t.signers := by rw [Bool.eq_false_iff.2 form]
    have name : z.name (links F Z C) = nameOf (.z (guard Z.exact #t.signers)) ⟨(links F Z C).hash (W.toldIn (links F Z C) x ls), a,
      F.hash (.inl (.ciphertext (G.table.ctResponse o.2)))⟩ := by rw [hz, ← hg]; rfl
    rw [if_neg form]
    refine .hash fun _ X Y _ e => ?_
    rw [val_wide, Low.val_noisy (a := at') (c := W) try' tok yes form old₀ free, val_drawn hi]
    refine le_of_le_of_eq (avg_le_avg fun u _ => ?_) (avg_response n a _ ..)
    rw [val_map]
    refine (val_yields (gives_padResponse hi wave.1 _ _ z (by rw [hz]; rfl) name _ _)).trans_le
      (e _ _ _ _ ⟨.still ok rfl (fun _ _ _ c => setAt_other _ _ c) rfl (fit (h := .cts [(setup E Z C).ctZ G.low.T o.2])
        (List.subset_cons_self ..) (List.mem_cons_self ..) (by rw [hz]; rfl) (by rw [hz]; rfl)), _, rfl, funext fun j => ?_⟩)
    rw [if_neg form, hy, ← name]
    refine noisy_all _ _ _ _ _ ?_
    rfl

theorem locked_keeps (G : Ground F Z C) {s : State E} {r : ℕ} {t rid view live} (h : s.run r = .locked t rid view live) (a x) :
    G.Keeps s r (.reply a x) := by
  intro i g l w _ hi all mem _
  have h' : (s.bare G.offset).run r = .locked t rid view fun a => (live a).map fun v => ((v.1.1.shown, v.1.2), 0) :=
    congrArg Run.bare h
  rw [step_reply h, thin_reply g h']
  simp only [bare_alive]
  by_cases al : s.Alive rid
  swap
  · rw [if_pos al, if_pos al]; exact .pure (.refuse all mem)
  rw [if_neg (not_not.2 al), if_neg (not_not.2 al)]
  rcases e : live a with _ | ⟨⟨k, o'⟩, tk⟩
  · exact .pure (.refuse all mem)
  simp only [Option.map_some, Option.elim_some]
  by_cases len : x.length = places #t.signers
  swap
  · rw [if_neg len, if_neg len]; exact .pure (.drop' (A := fun _ => False) all mem al.live .refl (List.Subset.refl _))
  rw [if_pos len, if_pos len]
  have tie := mem.runs r
  rw [h] at tie
  rcases tie with z | ⟨-, W, o, ls, wave, rfl, seeds, told, tries⟩
  · obtain ⟨_, _, _, _, e⟩ := al; cases e.symm.trans z
  obtain rfl := wave.2.1.2.1
  set n := g.batch (W.rid (links F Z C)) with hn
  have holds (a) : (s.run r).Holds (W.rid (links F Z C)) a ↔ (live a).isSome := by rw [h]; exact and_iff_right rfl
  have ok := (holds a).2 (by rw [e]; rfl)
  obtain ⟨try', tok⟩ := tries a _ e
  have post {out l' u} (sub : l ⊆ l') (within : G.Within w n (fun j => j = a ∧ (s.run r).Holds (W.rid (links F Z C)) a) l' u) :
      G.Post i (.reply a x) w (out, s.put r (.locked t (W.rid (links F Z C)) ((links F Z C).hash (W.toldIn (links F Z C) o ls))
        (update live a none))) l' (out, (s.bare G.offset).put r (.locked t (W.rid (links F Z C))
        ((links F Z C).hash (W.toldIn (links F Z C) o ls))
        (update (fun a => (live a).map fun v => ((v.1.1.shown, v.1.2), 0)) a none)), g) u := by
    have from' {b q} (m : update live a none b = some q) : b ≠ a ∧ live b = some q := by
      by_cases c : b = a
      · subst c; rw [update_self] at m; cases m
      · exact ⟨c, (update_of_ne c ..).symm.trans m⟩
    have z := Post.turn (x := .reply a x) (out := out) (r := r) (X := .locked t (W.rid (links F Z C))
      ((links F Z C).hash (W.toldIn (links F Z C) o ls)) (update live a none)) all mem al
      (within.mono (fun _ c => c.1 ▸ c.2) (List.Subset.refl _)) sub id
      (fun rid' b c => ⟨c.1, (holds b).2 (by obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 c.2; rw [(from' e).2]; rfl)⟩)
      (.inr ⟨al, W, o, ls, wave.mono sub, rfl, sub seeds, sub told, fun b q m =>
        have same := (within.1.same b fun c => (from' m).1 c.1).1
        ⟨same.1.trans (tries b q (from' m).2).1, (tries b q (from' m).2).2.keep same⟩⟩)
    exact ⟨rfl, Eq.trans (congrArg (fun k => (s.bare G.offset).put r (Run.locked t _ _ k))
      (comp_update (Option.map _) live a none).symm) z.bare, z.global, z.member, z.frame, z.next, z.logs⟩
  by_cases yes : Accepted #t.signers (fun j => x.getD j 0) tk
  · rw [if_pos yes, show (s.bare G.offset).s1 = G.offset i from congrArg (fun p : Secrets => G.offset p.id) mem.secrets,
      show (s.bare G.offset).secrets.id = i from congrArg (·.id) mem.secrets, mem.secrets]
    refine (respond_round (y := fun j => x.getD j 0) hi wave seeds told ok try' tok yes mem.share).grown.map ?_
    rintro _ l' _ u ⟨⟨within, v, rfl, rfl⟩, sub, -⟩
    exact post sub within
  · rw [if_neg yes]
    obtain ⟨B, reply, tries', signers, mu⟩ := W
    obtain ⟨L, coin, hB⟩ := wave.2.1.1
    obtain rfl : B = G.batch t L coin := hB
    exact .wide (k := fun _ => Pure.pure _) (Low.val_failed (y := fun j => x.getD j 0) try' tok.2.1 yes)
      (.pure (post (List.Subset.refl _) (.still ok rfl (fun _ _ _ _ => rfl) rfl fun _ => .inl)))
end Ground
end Graupel.Turns.Whole.Mirror
