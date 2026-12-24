import Gyre.Records.Witness.Toys
/-! # Witnesses at ten parties: a key is made, moves to another record and signs there, and the game can be won

Each run is a fixed list of moves with no call of the oracle, on the real or on the ideal service. The chance is over the seeds, the
oracle and the parties' draws, and it is very small: the moves name the headers, tags, sums and polynomials that one outcome of these makes true.
They ask for no parts. -/
noncomputable section
namespace Gyre.Records.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Suite gyre gyreGood Valid muOf)
open Gyre.Reshare (Committee)
open Gyre.Reshare.Witness (honest)
variable {p : Setup} {π : Primitives} {Γ : Suite}

/-- The honest members of `c` run one batch, which also lists `X`, under the name. They open the view of an attempt on `m` and send shares
of its last vector. The three vectors are those of an accepted attempt, and the stock verifier accepts its signature. -/
def Signs (H : Bytes → Out) (E : Rho → Mat) (c : Committee p) (X : Finset (Party p)) (m : Bytes) (o : List (Sent p π)) (s : State p π)
    (name : Label p π) : Prop := ∃ r rd s1 o₁ o₂ σ M D heads U, ∃ P : List Fq[X],
  (gyre.finish H (E name.bare.key.1) name.bare.key.2 s1 rd (muOf H (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) m)).run =
    ([o₁, o₂, P.map (eval 0)], some σ) ∧ Valid H (name.bare.key.1, E name.bare.key.1) name.bare.key.2 m σ ∧
  (∀ x ∈ P, x.natDegree ≤ c.f) ∧ (∀ j ∈ X, (M j).isSome) ∧ ∀ j ∈ honest c, ∃ y ∈ o, ∃ x ∈ s.procs,
    y.values = P.map (eval (c.point j)) ∧ x.party = j ∧ x.job = .sign name 0 1 r ∧ x.members.map (·.1) = some M ∧
    .shares ⟨D, heads, U ++ [.message m, .echoed, .shown o₁, .shown o₂]⟩ y.values ∈ x.said
/-- The table whose values are all 0. -/
def zeros : (x : In p π) → x.Out
  | .mask .. | .half .. | .tagKey .. | .tag .. | .kappa .. | .stream .. | .pad .. | .give .. | .deal .. | .coin .. => 0
theorem honest_first : #(honest first) = 4 := by decide

attribute [local irreducible] prepare keyPrepare keyFinish finish in
/-- The run to a signature. The corrupt members of the second committee list the key of the slot `a`, and the signing batch lists them. -/
theorem run_signs {z : Seeds p.N π} (hz : Fine z) (hp : p.rows + 16 ≤ 2 ^ 25) {c₁ c₂ : Committee p} {r r' X} (b : Both π c₁ c₂ r) (fit : c₂.Fit)
    (hX : p.C ∩ c₂.members = X) (one : #X ≤ 1) (q : Quorum c₂ X) (room : Room c₂ r' 140021)
    (hl : 2 * #(honest c₁) + #(honest c₂) ≤ p.procs) (a : Slot π) (ha : a.val = 0) (ideal : Prop) (enc H E m) :
    ∃ l : List (Move p π), l.length ≤ 1 + 72 * #(honest c₁) + 68 * #(honest c₂) ∧ (X = ∅ → ∀ mv ∈ l, ∀ i vk, mv ≠ .enrol i vk) ∧
      0 < chance p.C ideal (watch gyre H E enc l fun o s => ∃ name, Carried E c₁ c₂ s name ∧ Signs H E c₂ X m o s name ∧
        ∀ j ∈ X, ∃ i ∉ p.C, (i, name.root.purpose, name.record.keys j) ∈ s.seeds) := by
  subst hX
  have pos : a.val < #(honest c₁) := by have := b.quorum.quorum; have := b.ok₁.2.1; omega
  obtain ⟨τ₁, o, hκ, ho⟩ := key_tape
  obtain ⟨τ₂, o', rd, o₁, o₂, o₃, σ, hτ, ho', h10, opens, valid⟩ := sign_tape H E m
  obtain ⟨d₁, d₂, h⟩ := scene hz hp b.ok₁ b.ok₂ τ₁ fun y => nth τ₂ (y - 2944)
  obtain ⟨w, rfl, rfl, rfl, -, t₁, t₂⟩ := h ideal enc zeros
  obtain ⟨c₀, h₀, n₀, e₀⟩ := enrols (w := w) (Γ := gyre) (H := H) (E := E) (p.C ∩ c₂.members) inter_subset_left
  obtain ⟨c, name, K, a₁, hold, rfl, key, zero, n₁, hk, sl, car⟩ := carried gyreGood b t₁ hκ ho c₀ h₀ (fun _ => (w.z.kem a).1)
    (fun i hi j hj _ => card_le_one.1 one i hi j hj) (fun _ _ x e => by rw [w.apart e]; exact pos)
    (fun l hl => by rw [e₀, if_pos hl]) fit
  replace opens : (gyre.finish H (E name.bare.key.1) name.bare.key.2 plainKey.material.s1 rd
      (muOf H (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) m)).run = ([o₁, o₂, o₃], some σ) := by rw [key]; exact opens
  obtain ⟨c', D, heads, U, P, a₂, s₂, rfl, low, q⟩ := hold.signs r' q room (by omega) ⟨_, _, _, _, rfl⟩ t₂ (by rw [key]; exact hτ) ho' h10 zero opens
  have a₃ := a₂.mono le_rfl (T' := Toward name.record.com) (by rintro _ rfl; nofun)
  obtain ⟨l, e, n, no⟩ := (a₁.trans a₃).log
  replace valid : Valid H (name.bare.key.1, E name.bare.key.1) name.bare.key.2 m σ := by rw [key]; exact valid
  have sg : Signs H E name.record.com (p.C ∩ name.record.com.members) m (c'.log.map (·.2)) c'.s name := by
    refine ⟨r', rd, plainKey.material.s1, o₁, o₂, σ, listing name.record.com c.s.procs.length (p.C ∩ name.record.com.members), D, heads, U, P,
      opens, valid, low, fun j hj => listing_some.2 (mem_union_right _ hj), fun j hj => ?_⟩
    obtain ⟨n, y, x, h1, h2, h3, h4⟩ := q j hj
    exact ⟨y, List.mem_map.2 ⟨_, h1, rfl⟩, x, List.mem_of_getElem? h3, h2, h4⟩
  refine ⟨c'.log.map (·.1), ?_, fun x mv hm => ?_, ?_⟩
  · rw [List.length_map, e, List.length_append, n₀]; omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    rw [e, List.length_eq_zero_iff.1 (n₀.trans (by simp [x]))] at hy
    exact no y hy
  · refine c'.watch hz ⟨name, car _ _ a₃, sg, fun j hj => ?_⟩
    rw [hk j (mem_inter.1 hj).1, s₂]; exact sl a pos
/-- Witness. Honest parties alone draw link keys and make a key at 3 of 4. They move it to a record at 5 of 5 with another bound and other
points, and with one party in both. The newcomers store shares of the key's secret, and they sign. -/
theorem signs {z : Seeds ten.N π} (hz : Fine z) (hs : 9 ≤ π.slots) (ideal : Prop) (enc H E m) :
    ∃ l : List (Move ten π), l.length ≤ 629 ∧ (∀ mv ∈ l, ∀ i vk, mv ≠ .enrol i vk) ∧ 0 < chance ten.C ideal (watch gyre H E enc l
      fun o s => ∃ name, Carried E first second s name ∧ Signs H E second ∅ m o s name) := by
  obtain ⟨l, h1, h2, h3⟩ := run_signs hz (by decide) (c₂ := second) (X := ∅) (both_ten hs (by decide) (by omega) (by decide))
    (show #_ ≤ _ by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (room_ten le_rfl (by decide) (by omega)) (by decide)
    ⟨0, by omega⟩ rfl ideal enc H E m
  exact ⟨l, h1.trans (by decide), h2 rfl, by simpa using h3⟩
/-- Control. The corrupt member 8 of the second record lists the copy of a key that an honest party drew for the first record. The key still
moves, and a batch that lists member 8 signs. -/
theorem copied {z : Seeds ten.N π} (hz : Fine z) (hs : 9 ≤ π.slots) (ideal : Prop) (enc H E m) :
    ∃ l : List (Move ten π), l.length ≤ 629 ∧ 0 < chance ten.C ideal (watch gyre H E enc l fun o s => ∃ name,
      Carried E first mixed s name ∧ Signs H E mixed {8} m o s name ∧ ∃ i ∉ ten.C, (i, name.root.purpose, name.record.keys 8) ∈ s.seeds) := by
  obtain ⟨l, h1, -, h3⟩ := run_signs hz (by decide) (c₂ := mixed) (X := {8}) (both_ten hs (by decide) (by omega) (by decide))
    (show #_ ≤ _ by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (room_ten le_rfl (by decide) (by omega)) (by decide)
    ⟨0, by omega⟩ rfl ideal enc H E m
  exact ⟨l, h1.trans (by decide), by simpa only [mem_singleton, forall_eq] using h3⟩

/-- The adversary that makes the moves `l` and returns `out`. -/
def script (l : List (Move p π)) (out : Label p π × Bytes × Sig) : Adversary p π := fun _ => (fun _ => out) <$> plays l
theorem script_counted (l : List (Move p π)) (out) : Counted (script l out) 0 l.length := fun _ => by
  refine ⟨Prog.Calls.map ?_, Prog.Calls.map ?_⟩ <;> induction l with
  | nil => trivial
  | cons mv l ih => exact ⟨by simp, fun _ => Prog.Calls.map (by simpa using ih)⟩
theorem Cfg.wins {w : Scene p π} {H E} (c : Cfg w Γ H E) (hz : Fine w.z) {name : Label p π} {m σ NG N}
    (h : Valid H (name.bare.key.1, E name.bare.key.1) name.bare.key.2 m σ ∧ (∃ i, (c.s.stored i name).isSome) ∧ name.bare.Fit ∧
      c.s.Protects name.root ∧ ¬ c.s.Excused name.root m ∧ c.s.born.length ≤ NG ∧ (c.s.first.map (·.2.2)).sum ≤ N) :
    0 < chance p.C w.ideal (client w.enc Γ H E NG N (script (c.log.map (·.1)) (name, m, σ))) := by
  obtain ⟨bk, hb⟩ := Occurs.oracle ⟨_, c.occurs⟩
  refine chance_pos hz.drawn (r := (_, bk)) (mem_lawWith_seq.2 ⟨(((name, m, σ), c.s), bk), ?_, ?_⟩) h
  · obtain ⟨y, hy, e⟩ := mem_lawWith_map.1 hb
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    refine mem_lawWith_map.2 ⟨((((_, m, σ), c.s), y.1.2), y.2), ?_, rfl⟩
    rw [script, serve_map, serve_map]
    exact mem_lawWith_map.2 ⟨y, hy, by rw [e1]⟩
  · dsimp only
    erw [Engine.accepts_eq]; exact mem_lawWith_pure.2 rfl
set_option exponentiation.threshold 300 in
attribute [local irreducible] keyPrepare keyFinish in
/-- Control, for any good circuit. An adversary that meets the premises of the claims wins with a positive chance, under a name that has moved.
It holds a signature under one fixed key, which the parties make by luck. -/
theorem winnable (G : Γ.Good) {z : Seeds ten.N π} (hz : Fine z) (hs : 9 ≤ π.slots) (hs' : π.slots ≤ 2 ^ 40) [Countable π.kem.EK]
    (ideal : Prop) {enc : Text ten π → Bytes} (he : enc.Injective) (H E) : ∃ l name m σ NG N, Fair ten π enc (script l (name, m, σ)) 0 l.length ∧
      name.root.record.com = first ∧ name.record.com = second ∧ 0 < chance ten.C ideal (client enc Γ H E NG N (script l (name, m, σ))) := by
  have b : Both π first second 4830 := both_ten hs (by decide) (by omega) (by decide)
  obtain ⟨τ₁, o, hκ, ho⟩ := key_tape
  obtain ⟨d₁, d₂, h⟩ := scene hz (by decide) b.ok₁ b.ok₂ τ₁ 0
  obtain ⟨w, rfl, rfl, rfl, -, t₁, -⟩ := h ideal enc zeros
  have none : ten.C ∩ second.members = ∅ := by decide
  obtain ⟨c, name, K, a, -, com, key, -, -, -, -, car⟩ := carried G b t₁ hκ ho (Cfg.start (H := H) (E := E)) rfl (fun _ => w.spare.1)
    (by simp [none]) (by simp [none]) (by simp [none]) (by rw [Committee.Fit, none]; exact Nat.zero_le _)
  obtain ⟨⟨root, R, r, M, V, rfl, hr, hc, -⟩, fit, prot, _, K', -, -, -, st⟩ := car 0 c (.refl _)
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset ((c.s.procs.flatMap (·.said)).filterMap fun x => match x with
    | .vouch V => (match V.rest.getLast? with | some (.message m) => some m | _ => Option.none) | _ => Option.none).toFinset
  have hk : Online.Short plainKey.key := ⟨by simp [plainKey, KeyDraw.key, Common.size], by simp [plainKey, KeyDraw.key, Common.size]⟩
  obtain ⟨x, σ, hx⟩ := Online.zero_accepted H (E plainKey.2.2) hk 0 (muOf H (.of (plainKey.2.2, E plainKey.2.2) (image (E plainKey.2.2) plainKey.key)) m)
  have valid := Online.passOut_valid (a := (plainKey.2.2, E plainKey.2.2)) hk (Online.forward hk Online.inRange_zero hx).1
  rw [Engine.accepts_eq] at valid
  obtain ⟨l, e, n, -⟩ := a.log
  have len : (c.log.map (·.1)).length ≤ 298 := by
    rw [honest_first, show #(honest second) = 5 by decide] at n
    simpa [e, Cfg.start] using n
  refine ⟨c.log.map (·.1), _, m, σ, c.s.born.length, (c.s.first.map (·.2.2)).sum, ⟨by decide, by decide, hs', inferInstance, he,
    script_counted _ _, by rw [zero_add]; exact len.trans ((by decide : 298 ≤ 2 ^ 9).trans (Nat.pow_le_pow_right (by decide) (by decide))),
    hz.seats⟩, by rw [Label.root, hr, hc], com, ?_⟩
  refine c.wins hz ⟨by rw [key]; exact of_eq_true (by injection valid), ⟨3, by rw [st 3 (by decide)]; rfl⟩, fit, prot, ?_, le_rfl, le_rfl⟩
  rintro ⟨a, u, B, r', M', W, -, ok, f, e⟩
  have few : #(ten.C ∩ a.record.com.members) < a.record.com.T := by
    have := ok.2.1
    have : #(ten.C ∩ a.record.com.members) ≤ a.record.com.f := bare_com a ▸ Reshare.Name.Fit.com f
    omega
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_lt_add_right (few.trans_le e))
  obtain ⟨x, hx, -, -, -, said⟩ := (mem_filter.1 hj).2
  exact hm (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, List.mem_flatMap.2 ⟨x, hx, said⟩, by simp [Script.push]⟩))
/-- The toy primitives meet the premises of these theorems. -/
theorem toy_meets : Fine (p := ten) (toySeeds ten.N) ∧ 9 ≤ toy.slots ∧ toy.slots ≤ 2 ^ 40 ∧ Countable toy.kem.EK ∧
    ∃ enc : Text ten toy → Bytes, enc.Injective := ⟨toy_fine (by decide), le_rfl, by decide, inferInstance, encodes⟩
/-- The control on the toy primitives, with no premise left. -/
theorem toy_wins (G : Γ.Good) (ideal : Prop) (H E) : ∃ (enc : Text ten toy → Bytes) (𝒜 : Adversary ten toy) (a NG N : ℕ),
    Fair ten toy enc 𝒜 0 a ∧ 0 < chance ten.C ideal (client enc Γ H E NG N 𝒜) :=
  let ⟨enc, he⟩ := encodes (p := ten) (π := toy)
  let ⟨_, _, _, _, NG, N, h, _, _, h'⟩ := winnable G (toy_fine (by decide)) le_rfl (by decide) ideal he H E
  ⟨enc, _, _, NG, N, h, h'⟩
end Gyre.Records.Witness
