import Potluck.Threshold.Dom
import Potluck.Threshold.Shift
import Potluck.Threshold.Lagrange
/-! # Hop 4: the real signers against the inner layer of the simulator -/
namespace Faest.Thr
open Prog hiding pure bind
open Group
namespace Hid
set_option linter.unusedSectionVars false
variable {G : Group} [GF.IsField G.C.P.lam] (H : Query → G.C.Ans) (k : G.C.Key) (pk : PK G.C.P)

def HasVan (G : Group) : Prop := ∀ cor : List G.Party, cor.length ≤ G.f → ∃ z, Van cor z

open Shamir in
theorem hasVan (hf : G.f < G.t) (hn : G.n < 2 ^ G.C.P.lam) : HasVan G := fun l hl => by
  obtain ⟨z, hz⟩ := ((Deg.prod l (fun _ => 1) fun i => (G.point i).inverse).mono (n' := G.t - 1 + 1) (by omega)).coeffs
  have h1 : (prodL l fun j => 1 + 0 * (G.point j).inverse) = 1 := prodL_one fun _ => by rw [GF.zero_mul, GF.add_zero]
  rw [h1] at hz
  exact ⟨z, fun i => hz (G.point i), fun i hi => prodL_zero (f := fun j => 1 + G.point i * (G.point j).inverse) hi
    (by rw [GF.mul_inverse (point_ne_zero hn i), GF.add_self])⟩

/-- The secret with which the simulator's coins are consistent. -/
def shown : G.Opened → Secret G
  | none => (G.zeros, G.zeros)
  | some (_, a, σ) => (a, G.shownNodes σ)

/-- The state of both games, without the hidden coins. -/
structure Ghost (G : Group) where
  cor : List G.Party
  idx : List (Sid G × Nat)
  ids : Nat → Option (Sid G)
  pre : Nat → G.C.Presig
  op : Nat → G.Opened
  signed : G.C.Signed
  released : List (Sid G × Bits × G.C.Mu)
  ps : G.C.PreState

def sess (idx : List (Sid G × Nat)) (pre : Nat → G.C.Presig) (ω : Nat → Cs G) :=
  idx.map fun e => (e.1, pre e.2, Vector.ofFn (ω e.2).1)
def Ghost.real (g : Ghost G) (ω : Nat → Cs G) : Core G := ⟨⟨g.cor, sess g.idx g.pre ω, g.signed⟩, g.released⟩
def Ghost.sim (g : Ghost G) (ω : Nat → Cs G) : Inner G := ⟨g.cor, g.idx, g.op, fun j => (ω j).1⟩
def signersOf (o : Option (Sid G)) : List G.Party := o.elim [] (·.signers)

theorem lookup_sess (idx pre) (ω : Nat → Cs G) (sid) :
    (sess idx pre ω).lookup sid = (idx.lookup sid).map fun j => (pre j, Vector.ofFn (ω j).1) := by
  induction idx with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [sess, List.map_cons, List.lookup_cons]
    cases sid == a
    · exact ih
    · rfl

structure Good (g : Ghost G) : Prop where
  cor : g.cor.length ≤ G.f
  len : g.ps.presigs.length = g.idx.length
  get : ∀ j < g.idx.length, g.ps.presigs[j]? = some (g.pre j)
  idx : ∀ e ∈ g.idx, e.2 < g.idx.length ∧ g.ids e.2 = some e.1
  opened : ∀ j o, g.op j = some o → j < g.idx.length ∧ o.2 = ((g.pre j).a, val H (G.C.finish (g.pre j) o.1)) ∧
    ∃ sid msg, g.ids j = some sid ∧ (sid, msg, o.1) ∈ g.released
  used : ∀ j, g.ps.used.contains j = (g.op j).isSome
  signed : ∀ x ∈ g.ps.signed, x ∈ g.signed ∨ ∃ sid j msg, g.idx.lookup sid = some j ∧
    (sid, msg, val H (G.C.digest pk x.1)) ∈ g.released ∧ x.2 = val H (G.C.finish (g.pre j) (val H (G.C.digest pk x.1)))

abbrev D (g : Ghost G) := Dom (Cs := Cs G) g.idx.length (fun j => Same g.cor (signersOf (g.ids j)) (g.op j))
  (fun j => secret (g.pre j)) (fun j => shown (g.op j))

/-- The induction hypothesis, for the values of the rest of the two games. -/
def Below (ε : Rat) (V₁ : Core G → Rat) (V₂ : Inner G → G.C.PreState → Rat) : Prop :=
  ∀ g, Good H pk g → D g (fun ω => V₁ (g.real ω)) fun ω => V₂ (g.sim ω) g.ps + ε

/-- The game can still be won. -/
def Legal (l : List (Sid G × Bits × G.C.Mu)) : Prop :=
  (∀ e ∈ l, val H (G.C.digest pk e.2.1) = e.2.2) ∧ ∀ sid m m' mu mu', (sid, m, mu) ∈ l → (sid, m', mu') ∈ l → mu = mu'

/-- One query, followed by the rest of the games. -/
def Step (q : CoreQ G) (ε ε' : Rat) : Prop :=
  ∀ (V₁ : G.CoreApi.R q → Core G → Rat) (V₂ : G.CoreApi.R q → Inner G → G.C.PreState → Rat),
    (∀ r, Below H pk ε (V₁ r) (V₂ r)) → (∀ r s, 0 ≤ V₁ r s ∧ V₁ r s ≤ 1 ∧ (¬Legal H pk s.released → V₁ r s ≤ 0)) →
    (∀ r s ps, 0 ≤ V₂ r s ps) →
    Below H pk ε' (fun s => ex H (core G k pk q s) fun r => V₁ r.1 r.2)
      fun s ps => ex H ((G.inner pk q s).simulate (G.C.preOracles k pk) ps) fun r => V₂ r.1.1 r.1.2 r.2

variable {H k pk} {g : Ghost G} {ε : Rat}

theorem le_add {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by grind
theorem unit_nonneg : (0 : Rat) ≤ 1 / card G.K := by rw [← avg_ind_eq (0 : G.K)]; exact avg_nonneg fun _ => ind_nonneg _

theorem Good.find (h : Good H pk g) {sid j} (e : g.idx.lookup sid = some j) : j < g.idx.length ∧ g.ids j = some sid := by
  obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 e
  exact h.idx (sid, j) (by simp [e])

/-- The two games have shown the same so far. -/
theorem Good.const (hv : HasVan G) (hadm : Fits G) (h : Good H pk g) (a : Rat) : D g (fun _ => a) fun _ => a := by
  obtain ⟨z, hz⟩ := hv _ h.cor
  refine Dom.const (fun j _ => ⟨move g.cor (signersOf (g.ids j)) z (shown (g.op j)) (secret (g.pre j)) fun _ => G.noCoins,
    move_inj, same_move hz (fun _ _ => rfl) fun mu a σ e => ?_⟩) a
  have ⟨e1, e2⟩ := Prod.mk.inj (h.opened j _ e).2.1
  rw [e]
  exact ⟨rfl, e1.symm, fun _ => mac_none _ _, fun τ e => by subst e; exact select_shown hadm H e2.symm⟩

theorem answer {ρ : Type} {V₁ : ρ → Core G → Rat} {V₂ : ρ → Inner G → G.C.PreState → Rat}
    (ih : ∀ r, Below H pk ε (V₁ r) (V₂ r)) (h : Good H pk g) {j} (hj : j < g.idx.length) (ans : Cs G → ρ)
    (ha : ∀ a b c d, Same g.cor (signersOf (g.ids j)) (g.op j) a b c d → ans b = ans d) :
    D g (fun ω => V₁ (ans (ω j)) (g.real ω)) fun ω => V₂ (ans (ω j)) (g.sim ω) g.ps + ε :=
  Dom.answer (V₁ := fun r ω => V₁ r (g.real ω)) (V₂ := fun r ω => V₂ r (g.sim ω) g.ps + ε) hj (fun _ => ans) ha fun r => ih r g h

theorem step_ro (q) : Step H k pk (.base (.ro q)) ε ε := fun _ _ ih _ _ g h => ih (H q) g h

theorem step_sign (msg rho) : Step H k pk (.base (.sign msg rho)) ε ε := by
  intro V₁ V₂ ih _ _ g h
  simp only [core, base, Group.inner, Ctx.preOracles, bind_eq, pure_eq, simulate_query, simulate_pure, ex_bind, ex_pure]
  exact Dom.ex H _ fun σ => ih σ { g with signed := (msg, σ) :: g.signed, ps.signed := (msg, σ) :: g.ps.signed }
    ⟨h.cor, h.len, h.get, h.idx, h.opened, h.used, List.forall_mem_cons.2
      ⟨.inl List.mem_cons_self, fun x hx => (h.signed x hx).imp (List.mem_cons_of_mem _) id⟩⟩

theorem step_corrupt (i) : Step H k pk (.base (.corrupt i)) ε ε := by
  intro V₁ V₂ ih _ _ g h
  simp only [core, base, Group.inner, Ghost.real, Ghost.sim, bind_eq, pure_eq, simulate_pure, ex_bind, ex_pure]
  by_cases e : G.f ≤ g.cor.length
  · simp only [e, ite_true]; exact ih () g h
  · simp only [e, ite_false]
    exact (ih () { g with cor := i :: g.cor } ⟨Nat.lt_of_not_le e, h.len, h.get, h.idx, h.opened, h.used, h.signed⟩).coarser
      fun _ _ _ _ _ _ s => ⟨s.blob, fun o ho => s.out o fun e => ho ⟨e.1, fun m => e.2 (List.mem_cons_of_mem _ m)⟩, s.opened⟩

theorem step_ready (sid i) : Step H k pk (.ready sid i) ε ε := by
  intro V₁ V₂ ih _ _ g h
  simp only [core, Group.inner, Ghost.real, Ghost.sim, lookup_sess, Option.isSome_map, pure_eq, simulate_pure, ex_pure]
  exact ih ((g.idx.lookup sid).isSome && i ∉ g.cor) g h

theorem step_reveal (sid i) : Step H k pk (.base (.reveal sid i)) ε ε := by
  intro V₁ V₂ ih _ _ g h
  simp only [core, base, Group.inner, Ghost.real, Ghost.sim, lookup_sess, bind_eq, pure_eq, simulate_pure, ex_bind, ex_pure]
  by_cases e : i ∈ g.cor
  · simp only [e, ite_true]
    cases hj : g.idx.lookup sid with
    | none => exact ih (some G.noCoins) g h
    | some j =>
      simp only [Option.map_some, Option.elim_some, get_ofFn]
      exact answer ih h (h.find hj).1 (fun c => some (c.1 i)) fun _ _ _ _ s => congrArg _ (s.out i fun n => n.2 e)
  · simp only [e, ite_false]; exact ih none g h

theorem ex_round2 {pre : G.C.Presig} {op : G.Opened} (s : ∀ o, op = some o → o.2 = (pre.a, val H (G.C.finish pre o.1)))
    {c a mu m} (h : ¬(m = G.mac c a mu ∧ ∀ o, op = some o → ¬(mu = o.1 ∧ a = o.2.1))) (f) :
    ex H (G.round2 c pre.pub.ch2 mu a m) f = f (G.reply c mu a m op) := by
  unfold Group.round2
  by_cases hm : m = G.mac c a mu
  · obtain ⟨⟨mu', a', σ⟩, rfl, rfl, rfl⟩ : ∃ o, op = some o ∧ mu = o.1 ∧ a = o.2.1 :=
      Classical.byContradiction fun n => h ⟨hm, fun o e e' => n ⟨o, e, e'⟩⟩
    have ⟨e1, e2⟩ := Prod.mk.inj (s _ rfl)
    dsimp only at e1 e2
    rw [ite_eq_right (not_not_intro hm), reply, ite_eq_left ⟨rfl, rfl, hm⟩, e1, e2, bind_eq, ex_bind,
      ex_val H (noCoin_challenge _ _ _ _), val_finish]
    generalize val H (G.C.challenge pre.pub.ch2 pre.a _) = r
    cases r <;> rfl
  · rw [ite_eq_left hm]
    match op with
    | none => rfl
    | some (mu', a', σ) => rw [reply, ite_eq_right (by rintro ⟨rfl, rfl, e⟩; exact hm e)]; rfl

theorem step_round2 (hv : HasVan G) (hadm : Fits G) (sid i msg a m) :
    Step H k pk (.base (.round2 sid i msg a m)) ε (ε + 1 / card G.K) := by
  intro V₁ V₂ ih hV _ g h
  have refuse : D g (fun ω => V₁ .refused (g.real ω)) fun ω => V₂ .refused (g.sim ω) g.ps + (ε + 1 / card G.K) :=
    (ih .refused g h).le (fun _ => Rat.le_refl) fun _ => Rat.add_le_add_left.2 (le_add unit_nonneg)
  simp only [core, base, Group.inner, Ghost.real, Ghost.sim, lookup_sess]
  cases hl : g.idx.lookup sid with
  | none => exact refuse
  | some j =>
  by_cases hc : i ∈ g.cor ∨ i ∉ sid.signers
  · simp only [Option.map_some, hc, ite_true]; exact refuse
  have ⟨hj, hs⟩ := h.find hl
  have e (f) : ex H (((G.C.digest pk msg).lift fun q => ask (S := G.C.PreSig) (.ro q)).simulate (G.C.preOracles k pk) g.ps) f =
    f (val H (G.C.digest pk msg), g.ps) := rfl
  simp only [Option.map_some, hc, ite_false, bind_eq, pure_eq, simulate_bind, simulate_pure, ex_bind, ex_pure, e,
    ex_val H (noCoin_digest _ _ _), get_ofFn]
  generalize val H (G.C.digest pk msg) = mu
  have d1 := answer ih h hj (fun c => G.reply (c.1 i) mu a m (g.op j)) fun _ b _ d s => by
    have h2 := s.opened
    generalize g.op j = o at h2
    match o with
    | none => rfl
    | some (_, _, none) => simp only [reply, (h2 _ _ _ rfl i).2.1, Option.elim_none]
    | some (_, _, some σ) => simp only [reply, (h2 _ _ _ rfl i).2.1, Option.elim_some, (h2 _ _ _ rfl i).2.2 σ rfl]
  let B (c : Cs G) := m = G.mac (c.1 i) a mu ∧ ∀ o, g.op j = some o → ¬(mu = o.1 ∧ a = o.2.1)
  have d2 : D g (fun ω => ind (B (ω j))) fun _ => 1 / card G.K := by
    by_cases hb : ∀ o, g.op j = some o → ¬(mu = o.1 ∧ a = o.2.1)
    · obtain ⟨z, hz⟩ := hv _ h.cor
      obtain ⟨Ψ, h1, h2, h3⟩ := exists_forge hz (sg := signersOf (g.ids j)) (p := i)
        (by rw [hs]; exact ⟨Classical.byContradiction fun e => hc (.inr e), fun e => hc (.inl e)⟩) (secret (g.pre j))
        fun o e => ⟨(congrArg Prod.fst (h.opened j o e).2.1).symm, hb o e⟩
      exact Dom.trans (Dom.rare hj B Ψ h1 h2 fun c => avg_ind_le_of_unique fun e e' u v => h3 c e e' (u.1.symm.trans v.1))
        (h.const hv hadm _)
    · refine (h.const hv hadm (1 / card G.K)).le (fun ω => ?_) fun _ => Rat.le_refl
      rw [ind_false fun e : B _ => hb e.2]; exact unit_nonneg
  refine (d1.add d2).le (fun ω => ?_) fun ω => ?_
  · by_cases hb : B (ω j)
    · rw [ind_true hb, Rat.add_comm]
      exact Rat.le_trans (expect_le _ fun _ => (hV _ _).2.1) (le_add (hV _ _).1)
    · rw [ex_round2 (fun o e => (h.opened j o e).2.1) hb, ind_false hb, Rat.add_zero]; exact Rat.le_refl
  · rw [Rat.add_assoc]; exact Rat.le_refl

theorem step_release (hv : HasVan G) (hadm : Fits G) (hε : 0 ≤ ε) (sid msg mu) : Step H k pk (.release sid msg mu) ε ε := by
  intro V₁ V₂ ih hV hV₂ g h
  simp only [core, Group.inner, Ghost.real, Ghost.sim, lookup_sess]
  cases hl : g.idx.lookup sid with
  | none => exact ih (fun _ => G.zeros) g h
  | some j =>
  have ⟨hj, hs⟩ := h.find hl
  simp only [Option.map_some, pure_eq, ex_pure, get_ofFn]
  by_cases hL : ¬Legal H pk ((sid, msg, mu) :: g.released)
  · exact (h.const hv hadm 0).le (fun ω => (hV _ _).2.2 hL) fun ω => Rat.add_nonneg (expect_nonneg _ fun _ => hV₂ _ _ _) hε
  replace hL := Classical.not_not.1 hL
  have hmu : val H (G.C.digest pk msg) = mu := hL.1 _ List.mem_cons_self
  have h1 : Good H pk { g with released := (sid, msg, mu) :: g.released } :=
    ⟨h.cor, h.len, h.get, h.idx, fun j o e => have ⟨a, b, s, m, c, d⟩ := h.opened j o e; ⟨a, b, s, m, c, List.mem_cons_of_mem _ d⟩,
      h.used, fun x hx => (h.signed x hx).imp id fun ⟨s, j, m, a, b, c⟩ => ⟨s, j, m, a, List.mem_cons_of_mem _ b, c⟩⟩
  simp only [simulate_query, Ctx.preOracles, h.get j hj, h.used j]
  cases hop : g.op j with
  | some o =>
    obtain ⟨-, -, s, m, e, hr⟩ := h.opened j o hop
    obtain rfl : sid = s := Option.some.inj (hs.symm.trans e)
    have : mu = o.1 := hL.2 _ _ _ _ _ List.mem_cons_self (List.mem_cons_of_mem _ hr)
    exact answer ih h1 hj (fun c i => G.eval (c.1 i).s mu) fun _ _ _ _ s =>
      funext fun i => (s.opened mu o.2.1 o.2.2 (this ▸ hop) i).1
  | none =>
    simp only [Option.isSome_none, bind_eq, pure_eq, ex_bind, ex_pure, ex_val H (noCoin_digest _ _ _),
      ex_val H (noCoin_finish _ _ _), simulate_pure, hmu]
    generalize hσ : val H (G.C.finish (g.pre j) mu) = σ
    have h2 : Good H pk { g with
        released := (sid, msg, mu) :: g.released, op := put g.op j (some (mu, (g.pre j).a, σ))
        ps := { g.ps with used := j :: g.ps.used, signed := (msg, σ) :: g.ps.signed } } := by
      refine ⟨h.cor, h.len, h.get, h.idx, fun i o => ?_, fun i => ?_, List.forall_mem_cons.2 ⟨.inr ⟨sid, j, msg, hl, ?_⟩, h1.signed⟩⟩
      · by_cases e : i = j
        · simp only [e, put_same]; rintro ⟨⟩; exact ⟨hj, by rw [hσ], sid, msg, hs, List.mem_cons_self⟩
        · simp only [put_ne _ _ e]; exact h1.opened i o
      · by_cases e : i = j
        · simp [e]
        · simp [put_ne _ _ e, ← h.used i, e]
      · dsimp only; rw [hmu]; exact ⟨List.mem_cons_self, hσ.symm⟩
    have d := (answer ih h2 hj (fun c i => G.eval (c.1 i).s mu) fun _ _ _ _ s =>
      funext fun i => (s.opened mu _ _ (put_same _ _ _) i).1).coarser (R := fun j => Same g.cor (signersOf (g.ids j)) (g.op j))
      fun i _ _ _ _ _ s => ⟨s.blob, s.out, fun mu a σ e => s.opened mu a σ
        ((put_ne _ _ (by rintro rfl; rw [hop] at e; cases e)).trans e)⟩
    dsimp only at d
    rw [comp_put shown] at d
    obtain ⟨z, hz⟩ := hv _ h.cor
    refine (Dom.shift hj (move g.cor sid.signers z (G.zeros, G.zeros) ((g.pre j).a, G.shownNodes σ) fun _ => G.noCoins)
      move_inj ?_ d).eq (fun _ => rfl) fun ω => ?_
    · simp only [hop, hs]; exact same_move hz (fun _ _ => rfl) nofun
    · simp only [Ghost.sim, put_same]; rw [comp_put Prod.fst, move_fst]

theorem step_presign (sid given) : Step H k pk (.base (.presign sid given)) ε ε := by
  intro V₁ V₂ ih _ _ g h
  simp only [core, base, Group.inner, Ghost.real, Ghost.sim, lookup_sess, Option.isSome_map]
  by_cases hl : (g.idx.lookup sid).isSome = true
  · simp only [hl, ite_true]; exact ih .refused g h
  simp only [ite_eq_right hl, Ctx.preOracles, bind_eq, pure_eq, simulate_bind, simulate_query, simulate_pure, ex_bind, ex_pure,
    (samples_coins.vec _).simulate, (samples_coins.vec _).ex, (((samples_random _).vec _).vec _).simulate,
    (((samples_random _).vec _).vec _).ex, blob_eq, secret_dummy]
  refine Dom.ex H _ fun p => ?_
  have hop : g.op g.idx.length = none := by
    cases e : g.op g.idx.length with
    | none => rfl
    | some o => exact (Nat.lt_irrefl _ (h.opened _ o e).1).elim
  have h1 : Good H pk { g with
      idx := (sid, g.idx.length) :: g.idx, ids := put g.ids g.idx.length (some sid), pre := put g.pre g.idx.length p
      ps.presigs := g.ps.presigs ++ [p] } := by
    refine ⟨h.cor, by simp [h.len], fun i (hi : i < g.idx.length + 1) => ?_,
      List.forall_mem_cons.2 ⟨⟨Nat.lt_succ_self _, put_same _ _ _⟩, fun e he => ?_⟩, fun j o e => ?_, h.used,
      fun x hx => (h.signed x hx).imp id fun ⟨s, j, m, a, b, c⟩ => ⟨s, j, m, ?_, b, ?_⟩⟩ <;> dsimp only
    · by_cases e : i = g.idx.length
      · rw [e, put_same, ← h.len]; simp
      · rw [put_ne _ _ e, ← h.get i (by omega)]; exact List.getElem?_append_left (by rw [h.len]; omega)
    · have ⟨a, b⟩ := h.idx e he; exact ⟨Nat.lt_succ_of_lt a, (put_ne _ _ (Nat.ne_of_lt a)).trans b⟩
    · have ⟨a, b⟩ := h.opened j o e; simp only [put_ne _ _ (Nat.ne_of_lt a)]; exact ⟨Nat.lt_succ_of_lt a, b⟩
    · rw [List.lookup_cons, show (s == sid) = false from beq_false_of_ne (by rintro rfl; exact hl (by rw [a]; rfl))]; exact a
    · rw [put_ne _ _ (Nat.ne_of_lt (h.find a).1)]; exact c
  obtain ⟨w, w0, w1, w2⟩ := exists_density (fun i => i ∈ sid.signers ∧ i ∉ g.cor) fun i : G.Party => given[i]
  have w3 (F : Cs G → Rat) : (avg fun c : Cs G => w c.1 * F c) = avg fun v : Vector (Coins G) G.n => avg fun rs => avg fun rk =>
      F (fun i => if i ∈ sid.signers ∧ i ∉ g.cor then v[i] else given[i], rs, rk) := by
    simp only [avg_prod, avg_mul_left]; rw [← w2, ← Reg.vecToFun]
  have d := Dom.answer (Nat.lt_succ_self _) (fun x c => Outcome.ok (blobX sid.signers p.pub x c))
    (by intro _ _ _ _ s; have := Same.blob s p.pub; dsimp only at this; rw [put_same] at this; exact congrArg _ this)
    fun r => ih r _ h1
  dsimp only at d
  have d := Dom.weight (Nat.lt_succ_self _) (fun _ c => w c.1) (fun _ _ => w0 _)
    (by intro _ b _ d s; exact w1 _ _ fun i hi => Same.out s i (by rwa [put_same])) d
  rw [comp_put secret, ← put_self (fun j => shown (g.op j)) g.idx.length] at d
  refine (Dom.new d fun i hi => by rw [put_ne _ _ (Nat.ne_of_lt hi)]).eq (fun ω => ?_) fun ω => ?_
  · have hs (c : Cs G) : sess ((sid, g.idx.length) :: g.idx) (put g.pre g.idx.length p) (put ω g.idx.length c) =
        (sid, p, .ofFn c.1) :: sess g.idx g.pre ω := by
      simp only [sess, List.map_cons, put_same]
      exact congrArg _ (List.map_congr_left fun e he => by simp only [put_ne _ _ (Nat.ne_of_lt (h.idx e he).1)])
    simp only [put_same, Ghost.real, hs]; rw [w3]; rfl
  · have (c : Cs G) := comp_put Prod.fst ω g.idx.length c
    simp only [put_same, Ghost.sim, hop, shown, this]; rw [w3]; simp only [avg_add, avg_const]; rfl

theorem lost {α : Type} (W : α → G.C.Signed → Prop) (B : Prog G.CoreApi α) (s : Core G) (h : ¬Legal H pk s.released) :
    ex H (B.simulate (core G k pk) s) (fun r => ind (WinsCore pk H r.2 (W r.1))) ≤ 0 := by
  induction B generalizing s with
  | pure a =>
    rw [simulate_pure, ex_pure, ind_false fun e : WinsCore .. => h ⟨e.1, fun _ m m' _ _ u v => e.2.1 _ _ _ ⟨m, u⟩ ⟨m', v⟩⟩]
    exact Rat.le_refl
  | unif m f ih => rw [simulate_unif, ex_unif]; exact avg_le fun i => ih i s h
  | query q f ih =>
    rw [simulate_query, ex_bind]
    cases q with
    | base q => rw [core, bind_eq, ex_bind]; exact expect_le _ fun r => ih r.1 { s with base := r.2 } h
    | ready sid i => rw [core, pure_eq, ex_pure]; exact ih _ s h
    | release sid msg mu =>
      rw [core]; split <;> rw [pure_eq, ex_pure]
      · exact ih _ s h
      · exact ih _ _ fun l => h ⟨fun e he => l.1 e (List.mem_cons_of_mem _ he),
          fun _ _ _ _ _ u v => l.2 _ _ _ _ _ (List.mem_cons_of_mem _ u) (List.mem_cons_of_mem _ v)⟩

theorem below (hv : HasVan G) (hadm : Fits G) {α : Type} (W : α → G.C.Signed → Prop) (B : Prog G.CoreApi α) {n : Nat}
    (hB : B.AtMost isCoreRound2 n) :
    Below H pk (n * (1 / card G.K)) (fun s => ex H (B.simulate (core G k pk) s) fun r => ind (WinsCore pk H r.2 (W r.1)))
      fun s ps => ex H ((B.simulate (G.inner pk) s).simulate (G.C.preOracles k pk) ps) fun r => ind (W r.1.1 r.2.signed) := by
  have hε (n : Nat) : (0 : Rat) ≤ n * (1 / card G.K) := Rat.mul_nonneg Rat.natCast_nonneg unit_nonneg
  induction B generalizing n with
  | pure a =>
    intro g h
    simp only [simulate_pure, ex_pure]
    refine (h.const hv hadm (ind (W a g.ps.signed))).le (fun ω => ind_mono fun w => w.2.2 _ fun x hx => ?_) fun ω => le_add (hε n)
    exact (h.signed x hx).imp id fun ⟨s, j, m, a, b, c⟩ =>
      ⟨s, (g.pre j, .ofFn (ω j).1), (lookup_sess ..).trans (by rw [a]; rfl), ⟨m, b⟩, c⟩
  | unif m f ih =>
    intro g h
    simp only [simulate_unif, ex_unif]
    exact Dom.avg fun i => ih i (hB i) g h
  | query q f ih =>
    obtain ⟨n', h1, h2⟩ : ∃ n' : Nat, (∀ r, (f r).AtMost isCoreRound2 n') ∧
        Step H k pk q (n' * (1 / card G.K)) (n * (1 / card G.K)) := by
      clear ih
      rcases q with (_ | _ | _ | _ | _ | _) | _ | _
      · exact ⟨n, hB, step_ro _⟩
      · exact ⟨n, hB, step_sign _ _⟩
      · exact ⟨n, hB, step_corrupt _⟩
      · exact ⟨n, hB, step_presign _ _⟩
      · exact ⟨n, hB, step_reveal _ _⟩
      · have ⟨h1, h2⟩ : 1 ≤ n ∧ ∀ r, (f r).AtMost isCoreRound2 (n - 1) := hB
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
        exact ⟨n, h2, step_round2 hv hadm _ _ _ _ _⟩
      · exact ⟨n, hB, step_ready _ _⟩
      · exact ⟨n, hB, step_release hv hadm (hε n) _ _ _⟩
    have := h2 _ _ (fun r => ih r (h1 r))
      (fun r s => ⟨expect_nonneg _ fun _ => ind_nonneg _, expect_le _ fun _ => ind_le_one _, lost W (f r) s⟩)
      fun _ _ _ => expect_nonneg _ fun _ => ind_nonneg _
    simp only [simulate_query, simulate_bind, ex_bind]
    exact this

end Hid

theorem coreHop (G : Group) [GF.IsField G.C.P.lam] (hf : G.f < G.t) (hn : G.n < 2 ^ G.C.P.lam)
    (hadm : ∀ ch3, G.C.admissible ch3 = true → (G.C.revealed (ch3.setWidth _)).length ≤ G.C.P.Topen) : CoreHop G := by
  intro α H k pk B n hB W
  have e : (n : Rat) * (1 / card G.K) = n / 2 ^ G.C.P.lam := by simp [Rat.div_def, card_gf]
  rw [← e]
  exact (Hid.below (H := H) (k := k) (pk := pk) (Hid.hasVan hf hn) hadm W B hB
    ⟨[], [], fun _ => none, fun _ => ⟨⟨0, [], .replicate _ 0, .replicate _ 0, 0, G.zeros, G.zeros, 0⟩, G.zeros, #[]⟩,
      fun _ => none, [], [], {}⟩ ⟨Nat.zero_le _, rfl, nofun, nofun, nofun, fun _ => rfl, nofun⟩).start

end Faest.Thr
