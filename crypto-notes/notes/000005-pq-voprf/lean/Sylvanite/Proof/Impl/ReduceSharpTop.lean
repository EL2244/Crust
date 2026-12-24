import Sylvanite.Proof.Impl.ReduceChain
import Sylvanite.Spec.Cost.Sharp
/-! Linear weights with their own rates for tests, and what they sum to on the adversary. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
namespace Sylvanite.Impl.Chain
open Cost Final Final.Model Scheme
open Sylvanite.Comp hiding pure

/-- `v₂` and `v₂'` are for hash calls in the format of H2, `y` for the bytes of a check. -/
structure Lin2 extends Lin where
  (v₂ v₂' y : ℕ)

structure Under2 (τ : ℕ) (w : (timed.E ⊕ Bytes) ⊕ Srv → ℕ) (Λ : Lin2) : Prop where
  tick : ∀ n : ℕ, w (.inl (.inl n)) ≤ Λ.u * n
  hash : ∀ b : Bytes, b.length < τ → w (.inl (.inr b)) ≤
    if two b then Λ.v₂ + Λ.v₂' * b.length else Λ.v + Λ.v' * b.length
  call : ∀ q, Forger.Small (.inr q) → w (.inr q) ≤
    Λ.κ (srvMsg q).1.val + (if q.wCheck = 1 then Λ.y else Λ.x) * size (srvMsg q).2

def Lin.lift (Λ : Lin) : Lin2 := { Λ with v₂ := Λ.v, v₂' := Λ.v', y := Λ.x }

def Shape2 {α Lk} (τ : ℕ) (A : timed.Adv Srv (Srv.Ans Lk) (Option α)) (φ : Lin2 → ℕ) (p : α → Prop) : Prop :=
  ∀ w Λ, Under2 τ w Λ → A.Bound w (φ Λ) fun o => ∃ a, o = some a ∧ p a

theorem Shape2.coarse {α Lk τ} {A : timed.Adv Srv (Srv.Ans Lk) (Option α)} {φ p} (h : Shape2 τ A φ p) :
    Shape τ A (fun Λ => φ Λ.lift) p := fun w Λ x =>
  h w _ ⟨x.tick, fun b s => by simpa [Lin.lift] using x.hash b s, fun q s => by simpa [Lin.lift] using x.call q s⟩

theorem Shape2.mono {α Lk τ τ'} {A : timed.Adv Srv (Srv.Ans Lk) (Option α)} {φ p} (h : Shape2 τ A φ p)
    (e : τ ≤ τ') : Shape2 τ' A φ p := fun w Λ x => h w Λ ⟨x.tick, fun b s => x.hash b (s.trans_le e), x.call⟩

/-- The constants of the calls, when a byte weighs `z`. -/
def Lin2.each (Λ : Lin2) (z : ℕ) (n : Count) (c s : ℕ) : ℕ :=
  (Λ.κ 2 + 17 * z) * n.key + (Λ.κ 4 + 17 * z) * n.upkeep + (Λ.κ 3 + 17 * z) * s + (Λ.κ 5 + 17 * z) * n.eval +
    (Λ.κ 6 + 17 * z) * n.value + (Λ.κ 7 + 20 * (z + Λ.y)) * c + (Λ.κ 8 + Λ.κ 9 + 19 * z) * n.session +
    (Λ.κ 10 + 17 * z) * n.close

def Lin2.asks (Λ : Lin2) (n : Count) (x : Extra) (t l m : ℕ) : ℕ :=
  Λ.v' * l + (Λ.u * t + Λ.v * n.hash + Λ.v₂ * x.tests + Λ.v₂' * x.bytes + (Λ.x + Λ.y) * m +
    Λ.each (Λ.x + Λ.y) n n.check x.spare)

def Lin2.checks (Λ : Lin2) (n : Count) (x : Extra) (t l m : ℕ) : ℕ :=
  max Λ.v' Λ.v₂' * l + (Λ.u * t + max Λ.v Λ.v₂ * n.hash + Λ.y * x.bytes + Λ.x * m + Λ.each Λ.x n x.tests x.spare)

variable {α Lk : Type}

theorem each_cost {A : timed.Adv Srv (Srv.Ans Lk) α} {n c s} (a : AtServers A { n with check := c })
    (z : Calls A corrupts s) (Λ : Lin2) (y) : Calls A (fun q => Λ.κ (srvMsg q).1.val +
      (if q.wCheck = 1 then 20 * (y + Λ.y) else if q.wSession = 1 then 19 * y else 17 * y)) (Λ.each y n c s) := by
  have b := srv_bound a
  refine Calls.mono_weight (((((((((b.key.smul _).add (b.upkeep.smul _)).add (z.smul _)).add (b.eval.smul _)).add
    (b.value.smul _)).add (b.check.smul _)).add (b.session.smul _)).add (b.finish.smul _)) :) fun q => ?_
  rcases q with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [srvMsg, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck, Srv.wSession, Srv.wFinish, corrupts] <;>
    omega

theorem shape_asks {A : timed.Adv Srv (Srv.Ans Lk) α} {out t l m n x}
    (e : Effort A srvNums srvStrs out t l) (a : AtServers A n) (s : Cost.Asks A srvStrs corrupts x m) :
    Shape2 (2 ^ 30) (some <$> A) (·.asks n x t l m) fun _ => True := fun w Λ h => by
  refine (bound_dominate e.writes ((((((e.ticks.smul _).add (a.hash.smul _)).add (s.tests.smul _)).add
    (s.bytes.smul _)).add (Comp.Cost.smul _ s.calls)).add (each_cost (n := n) (c := n.check) a s.spare Λ _)) ?_).map _
    fun a _ => ⟨a, rfl, trivial⟩
  rintro ((k | b) | q) hq
  · exact (h.tick k).trans (by simp only [Sum.elim, mul_zero, add_zero]; omega)
  · dsimp only [Sum.elim] at hq ⊢
    split_ifs at hq with c
    · have := h.hash b (by simpa using c.2)
      rw [if_pos c]
      change _ ≤ ite (isOutput b = true) _ _ at this
      split_ifs at this ⊢ <;>
        simp only [size, List.map, List.sum_cons, List.sum_nil, add_mul, mul_add] at * <;> omega
    · omega
  · have c := h.call q (small_of (fits hq))
    have z := Nat.mul_le_mul_left (Λ.x + Λ.y) (size_le q)
    have y : (if q.wCheck = 1 then Λ.y else Λ.x) * size (srvMsg q).2 ≤ (Λ.x + Λ.y) * size (srvMsg q).2 :=
      Nat.mul_le_mul_right _ (by split <;> omega)
    dsimp only [Sum.elim]
    refine le_add_left ?_
    generalize Λ.x + Λ.y = X at *
    cases q <;> simp only [Srv.wCheck, Srv.wSession, mul_add, reduceIte, zero_ne_one] at c z y ⊢ <;> omega

theorem shape_checks {A : timed.Adv Srv (Srv.Ans Lk) Forgery} {t l m n x}
    (e : Effort A srvNums srvStrs forged t l) (a : AtServers A { n with check := x.tests })
    (s : Checks A x m) : Shape2 (2 ^ 30) (some <$> A) (·.checks n x t l m) (Brief m) := fun w Λ h => by
  refine (bound_and (bound_dominate e.writes (((((e.ticks.smul _).add (a.hash.smul _)).add
    (Comp.Cost.smul _ s.bytes)).add (s.calls.cost.smul _)).add (each_cost a s.spare Λ _)) ?_) s.calls).map _
    fun f x => ⟨f, rfl, ⟨x.1.1 _ (by simp [forged]), fun io y =>
      ⟨x.1.1 _ (by simp only [forged, List.mem_cons, List.mem_flatMap]; exact .inr ⟨io, y, by simp⟩),
        x.1.1 _ (by simp only [forged, List.mem_cons, List.mem_flatMap]; exact .inr ⟨io, y, by simp⟩)⟩⟩, x.2⟩
  rintro ((k | b) | q) hq
  · exact (h.tick k).trans (by simp only [Sum.elim, mul_zero, add_zero]; omega)
  · dsimp only [Sum.elim] at hq ⊢
    split_ifs at hq with c
    · have := h.hash b (by simpa using c.2)
      rw [if_pos c]
      have m1 := Nat.mul_le_mul_right b.length (le_max_left Λ.v' Λ.v₂')
      have m2 := Nat.mul_le_mul_right b.length (le_max_right Λ.v' Λ.v₂')
      have := le_max_left Λ.v Λ.v₂
      have := le_max_right Λ.v Λ.v₂
      generalize max Λ.v' Λ.v₂' = V' at *
      generalize max Λ.v Λ.v₂ = V at *
      split_ifs at * <;> simp only [size, List.map, List.sum_cons, List.sum_nil, add_mul, mul_add] at * <;> omega
    · omega
  · have c := h.call q (small_of (fits hq))
    have z := Nat.mul_le_mul_left Λ.x (size_le q)
    have y := Nat.mul_le_mul_left Λ.y (size_le q)
    dsimp only [Sum.elim]
    refine le_add_left ?_
    cases q <;> simp only [Srv.wCheck, Srv.wSession, mul_add, reduceIte, zero_ne_one, Nat.sub_self, Nat.sub_zero,
      zero_mul, one_mul, mul_zero, mul_one] at c z y ⊢ <;> omega

section victim
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ENNReal} {K : ClientCode cx S L X E ε} {n : Victim.Nums}

def toldAsks (n : Victim.Nums) (c : Count) (x : Extra) (t l m : ℕ) (Λ : Lin2) : ℕ :=
  let r := fun x => Victim.rt n Λ.u Λ.v Λ.v' x 0
  let y := Λ.u * (2 + 33 * n.b) + (Λ.x + Λ.y)
  let a := r (n.light, 0, 0) + r (n.pwd, 0, 0) + Λ.u * 2 ^ 28 + 19 * y
  Λ.u * 5 + (Λ.v' * l + (Λ.u * t + Λ.v * c.hash + Λ.v₂ * x.tests + Λ.v₂' * x.bytes + y * m +
    (a + Λ.κ 2) * c.key + (a + Λ.κ 4) * c.upkeep + (a + Λ.κ 3) * x.spare + (a + Λ.κ 5) * c.eval +
    (a + Λ.κ 6 + (Λ.x + Λ.y) * 2 ^ 17) * c.value + (a + Λ.κ 7) * c.check +
    (a + Λ.κ 8 + Λ.κ 9 + (Λ.x + Λ.y) * 2 ^ 22 + Λ.u * 2 ^ 36) * c.session + (a + Λ.κ 10) * c.close +
    (a + r n.load) * c.load + (a + r n.prep + 32 * r n.attempt) * c.start +
    (a + r n.pick + r n.close) * c.finish)) + (Λ.u * num(digestBytes + 15) + r (n.light, 0, 0))

theorem victim_few (St : Victim.Steps K n) {B : timed.Adv Told Told.Ans Bytes} {t l}
    (e : Effort B toldNums toldStrs (fun _ => []) t l) (few : Calls B (fun _ => 1) (2 ^ 90)) :
    Calls ((victimLayer cx Bytes).run (fun _ => some <$> B) ()) (1 - ·.wCheck) (2 ^ 90) :=
  (Victim.run_bound (w := Sum.elim (fun _ => 0) (1 - ·.wCheck)) (u := 0) (v₀ := 0) (v₁ := 0)
    (fun _ => Nat.zero_le _) St (fun _ _ _ => Nat.zero_le _) (ps := fun _ => 1) (t := 2 ^ 90)
    (fun _ _ _ _ _ => Nat.sub_le ..) (fun _ => Bound.map (Bound.of_cost (Comp.Cost.mono_weight (by
      rintro (_ | q)
      · exact le_rfl
      · rcases q with (_ | _ | _ | _ | _ | (_ | _ | _)) | _ <;> simp [Victim.toll, Victim.rest, Victim.rt])
      few)) _ fun x _ => ⟨x, rfl, trivial⟩) (m := 2 ^ 90) (by norm_num) (fun _ => few.map _)
    fun _ => (told_big e).map _).cost.mono (by simp [Victim.toll, Victim.rest, Victim.rt])

theorem Shape2.victim (St : Victim.Steps K n) (hn : S.nOut ≤ 32) {B : timed.Adv Told Told.Ans Bytes} {c x t l m}
    (a : Within B Told.srvCalls Told.cliCalls c) (z : Cost.Asks B toldStrs Told.spare x m)
    (e : Effort B toldNums toldStrs (fun _ => []) t l) (few : Calls B (fun _ => 1) (2 ^ 90)) :
    Shape2 (2 ^ 30) ((victimLayer cx Bytes).run (fun _ => some <$> B) ()) (toldAsks n c x t l m)
      fun _ => True := by
  intro w Λ hw
  have call : ∀ q, Forger.Small (.inr q) →
      w (.inr q) ≤ Λ.κ (srvMsg q).1.val + (Λ.x + Λ.y) * size (srvMsg q).2 := fun q s =>
    (hw.call q s).trans (add_le_add le_rfl (Nat.mul_le_mul_right _ (by split <;> omega)))
  have big : Calls (some <$> B) Victim.big 0 := (told_big e).map _
  classical
  unfold toldAsks
  dsimp only
  rw [toll_end]
  refine Victim.run_bound hw.tick St (fun b p s => (hw.hash b s).trans_eq (if_neg (by
      have : b.length < 2 ^ 31 := by omega
      simp only [Victim.pub, this, decide_true, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at p
      simp [p.2])))
    (ps := fun q => if Victim.Small q then sentCost { Λ.toLin with x := Λ.x + Λ.y } q else ⨆ x : {x : Bytes // x.length < 65535},
      (Victim.sent S.nOut x q).elim 0 fun g => w (.inr g)) ?_ (fun _ => Bound.map (bound_dominate e.writes
      ((((((((((((((((e.ticks.smul _).add (a.hash.smul _)).add (z.tests.smul _)).add (z.bytes.smul _)).add
        (Comp.Cost.smul _ z.calls)).add (a.key.smul _)).add (a.upkeep.smul _)).add
        (z.spare.smul _)).add (a.eval.smul _)).add (a.value.smul _)).add (a.check.smul _)).add (a.session.smul _)).add
        (a.close.smul _)).add (a.load.smul _)).add (a.start.smul _)).add (a.finish.smul _)) ?_) _
        fun x _ => ⟨x, rfl, trivial⟩) (m := 2 ^ 90) (by norm_num) (fun _ => few.map _)
      fun _ => big
  · intro q x g hx hg
    split_ifs with s
    · rcases q with (g | D | ⟨i, y⟩ | ⟨i, y⟩ | ⟨i, y⟩ | _) | x <;> cases hg
      · exact call _ s
      all_goals
        have hr : size (List.replicate S.nOut x) ≤ 32 * 65535 := by
          simp only [size, List.map_replicate, List.sum_replicate, smul_eq_mul]
          exact Nat.mul_le_mul hn (by omega)
        refine (call _ ⟨by simp [srvMsg]; try omega, ?_, s.1⟩).trans ?_
        · have := s.2
          simp only [srvMsg, List.forall_mem_cons, length_num, List.mem_replicate]
          simp <;> omega
        · simp only [srvMsg, sentCost, op_val, Victim.size_cons, length_num, List.length_singleton]
          refine add_le_add le_rfl (Nat.mul_le_mul_left _ ?_)
          have : size [] = 0 := rfl
          omega
    · have : Finite {x : Bytes // x.length < 65535} := (List.finite_length_lt _ _).to_subtype
      exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨x, hx⟩ (by rw [hg]; rfl)
  · rintro ((k | s) | q) hq
    · exact (hw.tick k).trans (by simp only [Sum.elim, mul_zero, add_zero]; omega)
    · dsimp only [Sum.elim] at hq ⊢
      split_ifs at hq with c
      · have := hw.hash s (by simpa using c.2)
        rw [if_pos c]
        change _ ≤ ite (isOutput s = true) _ _ at this
        split_ifs at this ⊢ <;>
          simp only [size, List.map, List.sum_cons, List.sum_nil, add_mul, mul_add] at * <;> omega
      · omega
    · have f := fits' hq
      obtain ⟨s, ne⟩ := told_small f
      dsimp only [Sum.elim]
      refine le_add_left ?_
      rw [if_pos s, Victim.toll, rt_eq]
      generalize Λ.x + Λ.y = X at *
      have ans : ∀ g, Victim.ans g ≤ 2 ^ 26 + 2 ^ 35 * g.wSession := by
        intro g; cases g <;> simp [Victim.ans, Srv.wSession]
      rcases q with (g | D | ⟨i, y⟩ | ⟨i, y⟩ | ⟨i, y⟩ | (⟨pk, _ | r⟩ | _) | _ | _) | x
      · have z := Nat.mul_le_mul_left (Λ.u * (2 + 33 * n.b) + X) (size_le g)
        have y := Nat.mul_le_mul_left Λ.u (ans g)
        simp only [Victim.rest, sentCost, toldMsg, toldStrs, Told.srvCalls, Told.cliCalls, Told.spare,
          Pw.srvCalls, Pw.cliCalls, List.map, List.sum_cons, List.sum_nil]
        generalize size (srvMsg g).2 = a at *
        generalize size (srvStrs g) = b at *
        generalize Victim.ans g = d at *
        rcases g with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [srvMsg, Victim.Nums.first, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck,
            Srv.wSession, Srv.wFinish, corrupts, op_val] at y z ⊢ <;> norm_num at y z ⊢ <;>
          ring_nf at y z ⊢ <;> omega
      · exact (ne _ rfl).elim
      all_goals
        unfold Victim.rest
        dsimp only
        try rw [rt_eq _ _ _ n.attempt (size _)]
        try rw [rt_eq _ _ _ n.close (size _)]
        simp only [sentCost, toldMsg, toldStrs,
          Told.srvCalls, Told.cliCalls, Told.spare, Pw.srvCalls, Pw.cliCalls, List.map, List.sum_cons,
          List.sum_nil, Victim.Nums.first, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck,
          Srv.wSession, Srv.wFinish, Cli.wLoad, Cli.wStart, Cli.wFinish, size, length_num, Option.toList]
        norm_num
        ring_nf
        omega
end victim

end Sylvanite.Impl.Chain
