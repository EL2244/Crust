import Complete.Final
import Complete.Octets
import Pins.SignerDef
/-! Controls of the game and of the bounds. -/
namespace MlDsa.Signer.Test
open Skel Skel.Q Skel.Dist Classical Join
variable {X : Type} (x : X) (O : XQ → Problems.Y)
attribute [local irreducible] Spec.keygen Spec.sign Fips.verify

theorem nat_octets {b : Bytes} (h : IsBytes b) : (octets b).nat = b := by
  rw [octets, Octets.nat, List.map_map]
  exact (List.map_congr_left fun v hv => Nat.mod_eq_of_lt (h v hv)).trans (List.map_id _)
theorem fault_won (s : Bool) (o : Forgery) {w : World} (h : w.fault = true) : Gives O (won s o w) true := by
  unfold won
  refine (Orc.gives_64 O _).bind ?_
  refine (Orc.gives_64 O _).bind ?_
  rw [if_pos h]; rfl
/-- A valid signature under a key that was not shown wins when no call was logged. -/
theorem fresh_wins (s : Bool) (o : Forgery) {w : World} (hx : o.1 ∉ w.exposed) (hl : w.log = [])
    (hv : Gives O (Fips.verify (w.keys.getD o.1 ([], [])).1 o.2.1.nat o.2.2.nat) (some true)) : Gives O (won s o w) true := by
  unfold won
  refine (Orc.gives_64 O _).bind ?_
  refine (Orc.gives_64 O _).bind ?_
  split
  · rfl
  · rw [if_neg (by rw [hl]; simpa using hx)]
    exact hv.bind rfl
/-- It wins on each seed and oracle under which an honest signature verifies. -/
theorem steal (s : Bool) (M : Octets) (rnd : Bytes) (ξ : Seed)
    (h : ∃ k l, Gives O (Spec.keygen (Problems.bytesOf ξ)) k ∧ Gives O (Spec.sign false false (reply k).2 M.nat rnd) l ∧
      IsBytes (reply l).1 ∧ Gives O (Fips.verify (reply k).1 M.nat (reply l).1) (some true)) :
    pv O (fun r => pv O (fun r => pv O ind (won s r.1 r.2)) ((after x M rnd r.1).via (fun w c => step (leaky c.2) w c.1) r.2))
      ((leaky x .keygen [[], [], [], Problems.bytesOf ξ]).map fun l => (Ans.seen (l.map outside),
        ({ seeds := [] ++ [Problems.bytesOf ξ], keys := [] ++ [reply l], fault := false || l.any (·.isFault) } : World))) = 1 := by
  have m : ∀ {α : Type} (w : World) (U : Orc α), ((lift U).mapQ (·, x)).via (fun w c => step (leaky c.2) w c.1) w = U.map (·, w) :=
    fun w U => by
      induction U with
      | ret a => rfl
      | ask p k ih =>
        rw [lift, Prog.mapQ, Prog.via]
        exact congrArg (Prog.ask p) (funext ih)
      | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  obtain ⟨k, l, a, b, c, d⟩ := h
  refine Eq.trans (Quant.Sd.pv_map O _ (((Spec.exec .keygen _).map _)) _) ?_
  rw [Quant.Sd.pv_map, pv_gives O (show Gives O (Spec.exec .keygen [[], [], [], Problems.bytesOf ξ]) k from a)]
  simp only [List.map_cons, outside, after]
  rw [pvia_map, m, Quant.Sd.pv_map, Quant.Sd.pv_map, pv_gives O b]
  exact pv_gives O (fresh_wins O s _ List.not_mem_nil rfl (by rw [nat_octets c]; exact d)) ind
attribute [local irreducible] Fips.keyGen Fips.signMu PPf.keyO PPf.keygenO PPf.signMuO Lang.stream hash in
/-- If the trial passes on a seed, the specification gives a key and a signature that verifies. -/
theorem trial_gives (M : Octets) (hM : Params.signs M.nat = true) (rnd : Seed) (ξ : Bytes) :
    ∃ b, Gives O ((Fips.keyGen ξ).bind (·.elim (.ret true) (Complete.rest fun _ => .ret (M.nat, rnd)))) b ∧ (b = false →
      ∃ k l, Gives O (Spec.keygen ξ) k ∧ Gives O (Spec.sign false false (reply k).2 M.nat (Problems.bytesOf rnd)) l ∧
        IsBytes (reply l).1 ∧ Gives O (Fips.verify (reply k).1 M.nat (reply l).1) (some true)) := by
  have kg := PPf.gives_keyGen O ξ
  obtain ⟨l, e⟩ := PPf.keygenO_eq O ξ
  cases c : PPf.keyO O ξ with
  | none => rw [c] at kg; exact ⟨true, kg.bind rfl, fun h => nomatch h⟩
  | some k =>
    rw [c] at kg e
    have z : reply (PPf.keygenO O ξ) = k := by rw [e, reply_append]; rfl
    obtain ⟨v, sg, y⟩ := Complete.reply_signMu O false k.2 (Lang.stream O .shake256 ((k.2.drop 64).take 64 ++ M.nat) 64) (Problems.bytesOf rnd)
    have s : Gives O (Fips.sign k.2 M.nat (Problems.bytesOf rnd)) v := by rw [(Complete.sign_eq hM false).2]; exact (Lang.hash_gives O ..).bind sg
    have r : ∀ b, Gives O (v.elim (.ret true) fun σ => (Fips.verify k.1 M.nat σ).map (· != some true)) b → Gives O (Complete.rest (fun _ => .ret (M.nat, rnd)) k) b := fun b h => by
      simp only [Complete.rest, Orc.bind_eq, Orc.ret_bind, hM, Bool.not_true, Bool.false_eq_true, if_false]
      exact s.bind (by cases v <;> exact h)
    cases v with
    | none => exact ⟨true, kg.bind (r _ rfl), fun h => nomatch h⟩
    | some σ =>
      have ok := PPf.fips_correct O ξ k.1 k.2 M.nat _ σ kg s
      refine ⟨false, kg.bind (r _ (ok.map _)), fun _ => ⟨_, PPf.signMuO O false k.2 _ (Problems.bytesOf rnd), PPf.gives_keygen O ξ, ?_,
        by rw [y]; exact Complete.sig_bytes sg, by rw [z, y]; exact ok⟩⟩
      rw [z, (Complete.sign_eq hM false).1]
      exact (Lang.hash_gives O ..).bind (PPf.gives_signMu O ..)
attribute [local irreducible] Fips.keyGen Fips.sign in
theorem trial_eq (A) : trial A = .coin (Problems.unifT Seed) fun ξ =>
    (Fips.keyGen (Problems.bytesOf ξ)).bind (·.elim (.ret true) (Complete.rest A)) :=
  congrArg (Prog.coin _) (funext fun _ => congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl))
attribute [local irreducible] Fips.keyGen Complete.rest in
/-- A program that shows its key loses with chance near 1. -/
theorem leak_loses (s : Bool) (M : Octets) (hM : Params.signs M.nat = true) (rnd : Seed) :
    1 - (1 / 2 ^ Params.keyBits + 2 / 2 ^ Params.callBits + 1 / 2 ^ 206) ≤ succ leaky s (thief x M (Problems.bytesOf rnd)) := by
  have c : V (trial fun _ => .ret (M.nat, rnd)) ≤ _ := Complete.complete _ 0 fun _ => trivial
  have e : V (.ret true) = 1 := by simp [V, Dist.Pr, Prog.run]
  have z : V (.ret false) = 0 := by simp [V, Dist.Pr, Prog.run]
  have n : (((0 : Nat) : Rat) + 2 ^ 17) ^ 2 / 2 ^ 240 = 1 / 2 ^ 206 := by decide +kernel
  have k := V_le₃ (P := .ret true) (A := ((thief x M (Problems.bytesOf rnd)).via (fun w c => step (leaky c.2) w c.1) {}).bind fun r => won s r.1 r.2)
    (B := trial fun _ => .ret (M.nat, rnd)) (C := .ret false) fun O => by
    rw [thief, trial_eq, Prog.via, pv_bind, pv_bind]
    show 1 ≤ E _ _ + E _ _ + 0
    rw [Rat.add_zero, ← E_add, ← Problems.PF.E_one (d := Problems.unifT Seed) Problems.PF.unifT_mass 1]
    refine E_mono _ fun ξ => ?_
    dsimp only
    obtain ⟨b, g, h⟩ := trial_gives O M hM rnd (Problems.bytesOf ξ)
    rw [pv_gives O g ind]
    cases b
    · exact le_of_eq' ((Rat.add_zero _).trans (steal x O s M _ ξ (h rfl))).symm
    · exact Rat.le_trans (le_of_eq' (Rat.zero_add 1).symm) (Rat.add_le_add_right.2 (pv_nonneg O (fun _ => pv_nonneg O (fun _ => pv_nonneg O ind_nonneg _) _) _))
  rw [e, z, ← wins_eq] at k
  rw [n, show ((0 : Nat) : Rat) + 2 = 2 by decide +kernel] at c
  unfold succ
  grind
/-- A program that replies nothing fails completeness. -/
theorem silent_fails : 1 ≤ Processor.wins (fun w c => step ((fun (_ : X) _ _ => .ret [.reply [] []]) c.2) w c.1) {} lost
    (.ask (.make, x) fun _ => .ret []) := by
  have e : V (.ret true) = 1 := by simp [V, Dist.Pr, Prog.run]
  rw [wins_eq, ← e]
  refine V_le fun O => le_of_eq' ?_
  simp only [Prog.via, step, Prog.map, Prog.bind, pv]
  refine ((E_congr _ (g := fun _ => ind true) fun ξ => pv_gives O (a := true) ?_ ind).trans (Problems.PF.E_one Problems.PF.unifT_mass _)).symm
  unfold lost
  rw [List.mapM_nil]
  rfl
/-- It fails on M' and on μ, for an empty σ and for one byte. -/
theorem mute_fails (σ : Bytes) (hσ : σ.length ≤ 1) (ext : Bool) (M : Octets) (hM : Params.signs M.nat = true) (rnd : Seed) :
    1 ≤ Processor.wins (fun w c => step (mute σ c.2) w c.1) {} lost (.ask (.make, x) fun a =>
      ((lift (do hash .shake256 ((← hash .shake256 (said a) 64) ++ M.nat) 64)).mapQ (·, x)).bind fun μ =>
        .ask (.sign 0 false ext (if ext then octets μ else M) rnd, x) fun _ => .ret M) := by
  have e : V (.ret true) = 1 := by simp [V, Dist.Pr, Prog.run]
  have m : ∀ {α β : Type} (w : World) (U : Orc α) (f : α → Prog (Cmd × X) Ans β),
      (((lift U).mapQ (·, x)).bind f).via (fun w c => step (mute σ c.2) w c.1) w = U.bind fun a => (f a).via (fun w c => step (mute σ c.2) w c.1) w :=
    fun w U f => by
      induction U with
      | ret a => rfl
      | ask p k ih =>
        rw [lift, Prog.mapQ, Prog.bind, Prog.via]
        exact congrArg (Prog.ask p) (funext ih)
      | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  rw [wins_eq, ← e]
  refine V_le fun O => le_of_eq' ?_
  rw [Prog.via, pv_bind, pv_bind]
  refine ((E_congr _ (g := fun _ => ind true) fun ξ => ?_).trans (Problems.PF.E_one Problems.PF.unifT_mass _)).symm
  refine (Quant.Sd.pv_map O _ (Spec.keygen _) _).trans ((pv_gives O (PPf.gives_keygen O _) _).trans ?_)
  generalize PPf.keygenO O _ = l
  have s : said (.seen (l.map outside)) = (reply l).1 := by
    induction l with
    | nil => rfl
    | cons y l ih => cases y <;> first | rfl | exact ih
  rw [m, pv_bind, s, Orc.bind_eq, pv_bind, pv_gives O (Orc.gives_64 O _), pv_gives O (Orc.gives_64 O _)]
  rcases c : reply l with ⟨_ | ⟨a, pk⟩, sk⟩ <;> simp only [Prog.via, step, List.nil_append, List.getElem?_cons_zero, mute, Prog.map, Prog.bind, pv] <;>
    refine pv_gives O (a := true) ?_ ind <;> unfold lost
  · rw [List.mapM_nil]
    show true = (_ || true || _)
    simp
  · have v : ∀ m, Gives O (Fips.verify (a :: pk) m σ) (some false) := fun m => by rw [Orc.verify_eq, if_pos (.inr (by omega))]; rfl
    refine (Orc.gives_mapM (g := fun _ => true) _ fun z hz => ?_).bind ?_
    · rw [List.mem_singleton.1 hz]
      refine (Orc.gives_64 O _).bind ((Orc.gives_64 O _).bind ((v _).bind ?_))
      cases ext
      · exact (Bool.or_eq_true_iff.2 (.inr (by simp [hM]))).symm
      · exact (Bool.or_eq_true_iff.2 (.inr (by simp [hM, nat_octets (Orc.bytesOf_small _)]))).symm
    · show true = (_ || true)
      simp

/-! The terms beside the advantages, for 2^10 keys and 2^64 signing calls. -/
theorem numbers : rest (2 ^ 64) ≤ 1 / 2 ^ 172 ∧ rest (2 ^ 120) ≤ 1 / 2 ^ 134 ∧ rest (2 ^ 128) ≤ 1 / 2 ^ 126 ∧
    restQ (2 ^ 64) ≤ 1 / 2 ^ 124 ∧ restQ (2 ^ 100) ≤ 1 / 2 ^ 52 ∧ restQ (2 ^ 120) ≤ 1 / 2 ^ 12 := by decide +kernel
/-- Summed over the keys, the terms stay below 1 up to these counts and not beyond. -/
theorem reach : 2 ^ 10 * rest (2 ^ 192) ≤ 1 / 2 ^ 52 ∧ 2 ^ 10 * rest (2 ^ 240) ≤ 1 / 2 ^ 4 ∧ 1 ≤ 2 ^ 10 * rest (2 ^ 245) ∧
    2 ^ 10 * restQ (2 ^ 96) ≤ 1 / 2 ^ 50 ∧ 1 ≤ 2 ^ 10 * restQ (2 ^ 122) := by decide +kernel
/-- These are the terms of Bound and BoundQ. -/
theorem rest_is {run : X → Exec} {off ε P} (h : Bound run off ε P) (s A q) (a : A.Budget (fun c => off c.2 c.1) 0) (b : A.Budget (·.1.isXof) q)
    (c : A.Budget (·.1.isMake) (2 ^ 10)) (d : A.Budget (·.1.isSign) (2 ^ 64)) :
    succ run s A ≤ lsum (List.range (2 ^ 10)) fun g => ε A g (all q (2 ^ 10) (2 ^ 64)) s + rest q :=
  Rat.le_trans (h s A q _ _ a b c d).1 (le_of_eq' (congrArg _ (funext fun _ => Rat.add_assoc ..)))
theorem restQ_is {run : X → Exec} {off ε P} (h : BoundQ run off ε P) (s G A q) (p : Quant.Plain A) (a : A.Budget (fun c => off c.2 c.1) 0 0)
    (b : A.Budget (·.1.isXof) 1 q) (c : A.Budget (·.1.isMake) 0 (2 ^ 10)) (d : A.Budget (·.1.isSign) 0 (2 ^ 64)) :
    succ run s (A.den fun U => (lift U).mapQ (·, x)) ≤
      lsum (List.range (2 ^ 10)) fun g => 2 * (1 + 1 / 2 ^ 60) * ε G A g (all q (2 ^ 10) (2 ^ 64)) s + restQ q :=
  Rat.le_trans (h s G A x q _ _ 1 (by decide) p a b c d).1 (le_of_eq' (congrArg _ (funext fun _ => by unfold restQ restC; grind)))
/-! The bounds of completeness. -/
/-- One key and one signature of the algorithms, one key and one call of a binary, and 2^10 keys with 2^32 calls and queries; with 2^47 calls the bound is above 1. -/
theorem rare : (1 / 2 ^ Params.keyBits + 2 / 2 ^ Params.callBits + 1 / 2 ^ 206 : Rat) ≤ 1 / 2 ^ 71 ∧ miss 0 1 1 ≤ 1 / 2 ^ 55 ∧
    miss (2 ^ 32) (2 ^ 10) (2 ^ 32) ≤ 1 / 2 ^ 14 ∧ 1 ≤ miss 0 (2 ^ 10) (2 ^ 47) := by decide +kernel
/-- These are the bounds of Complete and Answers. -/
theorem trial_rare (h : Complete) (A) (a : ∀ k, (A k).Budget (fun _ => 1) 0) :
    ((trial A).run (lazy (FinSum.univ Problems.Y)) []).Pr (·.1) ≤ 1 / 2 ^ 71 := Rat.le_trans (h A 0 a) (by decide +kernel)
theorem miss_is {run : X → Exec} {off} (h : Answers run off) (A : Prog (Cmd × X) Ans Octets) (q k n) (a : A.Budget (fun c => off c.2 c.1) 0) (b : A.Budget (·.1.isXof) q)
    (c : A.Budget (·.1.isMake) k) (d : A.Budget (·.1.isSign) n) :
    Processor.wins (fun w c => step (run c.2) w c.1) {} lost A ≤ miss q k n := h A q k n a b c d
end MlDsa.Signer.Test
