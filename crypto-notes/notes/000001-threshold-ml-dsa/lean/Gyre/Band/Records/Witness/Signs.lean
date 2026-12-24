import Gyre.Band.Records.Witness.Count
import Gyre.Band.Engine.Witness.Armed
/-! # Witness: with wide masks, a key is made on real links, moves to another record and signs there

The run is that of `Gyre.Records.Witness.Ten`, with dealings long enough for an attempt with wide masks. It is a fixed list of moves with no call
of the oracle, and its chance is very small. It asks for no parts. -/
noncomputable section
namespace Gyre.Band.Records.Witness
open Common Classical Finset Polynomial Gyre.Records Gyre.Records.Witness
open Gyre.Circuit (keyPrepare keyFinish nth nth_val)
open Gyre.Engine (Setup Party Plan View together Valid muOf prepareAll readyIn spend)
open Gyre.Engine.Witness (together_one)
open Gyre.Band.Engine (band good atLeast atLeast_run)
open Gyre.Band.Engine.Witness (set_path3 openings_four opened_of)
open Gyre.Reshare (Committee)
open Gyre.Reshare.Witness (honest cast_inj cast_ne)
variable {p : Setup} {π : Primitives} {w : Scene p π} {H : Bytes → Out} {E : Rho → Mat}

attribute [local irreducible] Band.Circuit.prepare keyPrepare keyFinish Band.Circuit.finish Band.Circuit.outcome in
/-- A tape on which one attempt is prepared that the message `m` makes an accepted one. -/
theorem sign_tape (H : Bytes → Out) (E : Rho → Mat) (m : Bytes) : let ρ := plainKey.2.2; let t := image (E ρ) plainKey.key
    ∃ (τ : Fin 155759 → Fq) (o : List (List Fq)) (r : Band.Circuit.Ready Fq) (o₁ o₂ o₃ o₄ : List Fq) (σ : Sig),
      (Band.Circuit.prepare (E ρ) τ).run = (o, some r) ∧ (o.map List.length).sum ≤ 16 ^ 6 ∧ o.length ≤ 10 ∧
      (band.finish H (E ρ) t plainKey.material.s1 r (muOf H (.of (ρ, E ρ) t) m)).run = ([o₁, o₂, o₃, o₄], some σ) ∧ Valid H (ρ, E ρ) t m σ := by
  intro ρ t
  obtain ⟨τ, o, hκ, -⟩ := key_tape
  obtain ⟨Φ, hΦ⟩ := Band.Circuit.Main.prepares (E ρ)
  obtain ⟨o', r₀, hr₀, h10, ho'⟩ := Band.Engine.Witness.tape_fits (E ρ)
  let mu := muOf H (.of (ρ, E ρ) t) m
  obtain ⟨x, σ, hx⟩ := Band.accepted H (E ρ) plainKey.key r₀.d mu (Gyre.Circuit.size_key _).1 (Gyre.Circuit.size_key _).2
  rw [Band.Circuit.attempt_law, PMF.mem_support_map_iff] at hx
  obtain ⟨δ, -, hδ⟩ := hx
  have hτ := hΦ (fun _ => Gyre.Circuit.Witness.low) δ
  rw [hr₀] at hτ
  have hf := Band.Circuit.finish_run H (E ρ) plainKey.key r₀.d mu δ
  rw [hδ] at hf
  have hxy := hδ
  unfold Band.Circuit.outcome at hxy
  dsimp only at hxy
  obtain ⟨hy1, hy2⟩ := Prod.mk.inj hxy
  have hacc : x.2.2 ≠ none := fun hn => by
    rw [hy1, signature, hn] at hy2
    exact absurd hy2 (by simp)
  have h4 : (Band.Circuit.openings r₀.d x).length = 4 := openings_four hacc (by
    rw [← hy1] at hacc ⊢
    exact opened_of hacc)
  obtain ⟨o₁, o₂, o₃, last, hos⟩ : ∃ a b c d, Band.Circuit.openings r₀.d x = [a, b, c, d] := by
    match Band.Circuit.openings r₀.d x, h4 with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  refine ⟨_, o', _, o₁, o₂, o₃, last, σ, hτ, ho', h10.le, ?_, ?_⟩
  · rw [← hos]; show (atLeast 3 (Band.Circuit.finish H (E ρ) t (modq plainKey.key.1) (δ.ready (E ρ) r₀.d) mu)).run = _
    rw [atLeast_run, hf, h4]; simp
  · have := Band.Circuit.Main.signs H E _ (Φ (fun _ => Gyre.Circuit.Witness.low, δ)).1 _ (δ.ready (E ρ) r₀.d) m σ (congrArg Prod.snd hκ)
    rw [Gyre.Circuit.Main.generates.2] at this
    exact this (congrArg Prod.snd hτ) (congrArg Prod.snd hf)
attribute [local irreducible] Band.Circuit.prepare keyPrepare keyFinish Band.Circuit.finish Band.Circuit.outcome in
/-- The honest holders prepare and check one attempt, open three vectors on the message, and send their shares of the last one. -/
theorem holders_sign {c : Cfg w band H E} {name K} (h : Holds c name K) (r : ℕ) {X} (q : Quorum name.record.com X)
    (room : Room name.record.com r 158703) (hl : c.s.procs.length + #(honest name.record.com) ≤ p.procs) {J τ}
    (hJ : J (.sign name 0 1 r)) (tapes : Tapes w J name.record.com fun y => nth τ (y - 2944)) {o rd s1 m o₁ o₂ o₃ o₄ σ}
    (hτ : (Band.Circuit.prepare (E name.bare.key.1) τ).run = (o, some rd)) (ho : (o.map List.length).sum ≤ 16 ^ 6) (h10 : o.length ≤ 10)
    (hs1 : (fun i => (K i).eval 0) = s1) (opens : (band.finish H (E name.bare.key.1) name.bare.key.2 s1 rd
      (muOf H (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) m)).run = ([o₁, o₂, o₃, o₄], some σ)) :
    ∃ c' D heads U, ∃ P : List Fq[X], After (69 * #(honest name.record.com)) {.sign name 0 1 r} c c' ∧ c'.s.seeds = c.s.seeds ∧
      P.map (eval 0) = o₄ ∧ (∀ x ∈ P, x.natDegree ≤ name.record.com.f) ∧ 0 < (c'.s.first.map (·.2.2)).sum ∧
      ∀ j ∈ honest name.record.com, ∃ n o x,
        (.release n, o) ∈ c'.log ∧ o.values = P.map (eval (name.record.com.point j)) ∧ c'.s.procs[n]? = some x ∧ x.party = j ∧
        x.job = .sign name 0 1 r ∧ x.members.map (·.1) = some (listing name.record.com c.s.procs.length X) ∧
        .shares ⟨D, heads, U ++ [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃]⟩ o.values ∈ x.said := by
  obtain ⟨slot, c₀, a₀, ok, s₀, -, -, at₀⟩ := begin c (.sign name 0 1 r) q K h.seeded h.listed nofun hl
    fun n hn i hi => by cases hn; rw [h.stored i hi]; rfl
  set B := whole (.sign name 0 1 r) c.s X slot K
  have kk : B.Keyed c₀.s := (h.keyed rfl X slot).mono a₀
  obtain ⟨ht, hg⟩ := tapes B _ hJ rfl rfl ok
  have hs : 158703 ≤ Reshare.size (B.job.task, B.M) B.D := Room.size (job := .sign name 0 1 r) room ⟨_, rfl⟩
  have hall : (prepareAll band (E name.bare.key.1) 1 fun x => (B.tape w x).eval 0).run = (o, [.ret (some rd)]) := by
    refine (congrArg (fun τ => (together true 10 [Band.Circuit.prepare (E name.bare.key.1) τ]).run) (funext fun i : Fin 155759 =>
      (ht (2944 + 155759 * 0 + i) (lt_of_lt_of_le (show _ < 158703 by have := i.2; omega) (hs.trans_eq (size_eq B)))).trans
        (show nth _ _ = τ i by rw [show 2944 + 155759 * 0 + i.val - 2944 = i.val by omega, nth_val]))).trans ?_
    rw [together_one _ (by rw [hτ]; exact h10), hτ]
    rfl
  have hB : min 1 ((Reshare.size (B.job.task, B.M) B.D - 2944) / band.len) = 1 :=
    min_eq_left ((Nat.le_div_iff_mul_le (by decide)).2 (show 1 * 155759 ≤ _ by omega))
  obtain ⟨c₁, U, sd₁, y₁, -, h1, h2⟩ := to_lock good hg ok kk at₀ (d := prepareAll band (E name.bare.key.1) 1 fun x => (B.tape w x).eval 0)
    (rest := fun left => spend band H (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) name.bare.key.2 s1 0 2 none (readyIn left)) (by
      refine (if_pos (show 2944 ≤ Reshare.size (B.job.task, B.M) B.D by omega)).trans ?_
      rw [hB, Gyre.Engine.sign_eq, ← hs1]) (by rw [hall]; exact ho) (by rw [hall]; exact h10)
  rw [hall] at h1
  replace h1 : (B.plan w band H E U).1.map (eval 0) =
    spend band H (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) name.bare.key.2 s1 0 2 none [rd] := h1
  obtain ⟨pth, y, f⟩ := set_path3 (p := p) H good rfl (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) name.bare.key.2 s1 m rd
    (o₁ := o₁) (o₂ := o₂) (o₃ := o₃) (o₄ := o₄) False (B.plan w band H E U).2 (congrArg Prod.fst opens)
  -- the first opening after the message names one attempt
  obtain ⟨g1, g2⟩ := plan_append (w := w) (Γ := band) (H := H) (E := E) (B := B) U [.message m, .echoed]
  rw [h2, Bool.true_or] at g2
  rw [h1, Gyre.Engine.spend_none _ _ _ _ _ _ 1 (by simp)] at g1
  replace g1 := g1.trans (congrArg Prod.fst (Gyre.Engine.spend_settle (Γ := band) H _ _ _ 0 1 (some m) [rd]))
  obtain ⟨f1, f2⟩ := Gyre.Engine.spend_front good H (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) name.bare.key.2 s1 0 0 m
    (rs := [rd]) (by simp)
  replace f1 := (congrArg (·.front.1) g1).trans f1
  replace f2 := (congrArg (·.front.2.2.length) g1).trans (congrArg List.length f2)
  rw [Plan.front_map] at f1 f2
  rw [← h1] at pth f
  have e1 := (plan_append (w := w) (Γ := band) (H := H) (E := E) (B := B) U [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃]).1.trans f
  have low := plan_low (w := w) (H := H) (E := E) good kk (U ++ [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃])
  generalize hd : (B.plan w band H E (U ++ [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃])).1 = d at e1 low
  obtain ⟨P, d, rfl⟩ : ∃ v d', d = .tell v d' := by cases d <;> first | exact ⟨_, _, rfl⟩ | cases e1
  obtain ⟨c₂, sd₂, y₂, -⟩ := follow good hg [.message m, .echoed] (ok.mono y₁.after.book) (kk.mono y₁.after) y₁.here
    ⟨pth.1, pth.2.1, trivial⟩ (by simp) (by simp)
  generalize hd' : (B.plan w band H E (U ++ [.message m, .echoed])).1 = d' at f1 f2
  obtain ⟨v, note, d', rfl⟩ : ∃ v n k, d' = .show v n k := by cases d' <;> first | exact ⟨_, _, _, rfl⟩ | cases f1
  have y₁₂ := y₁.trans y₂
  obtain ⟨c₃, y₃, -, q₃⟩ := group (fun _ => rfl) (fun j => .release (B.num j)) nofun (fun _ => [])
    (fun _ _ s _ => ∃ k, (B.sid, (⟨B.D, B.heads w, U ++ [.message m, .echoed]⟩ : Script p π), k) ∈ s.first)
    (fun _ _ _ _ _ a z => z.imp fun _ x => a.old x) y₂.here fun j hj _ c' x _ e =>
      step_listed e (g2 ▸ place_is good kk (y₁₂.after.trans x) hj hd' _) (fun i => v.map (eval (B.job.com.point i))) rfl
  have y₁₃ := y₁₂.trans y₃
  obtain ⟨c₄, sd₄, y₄, -⟩ := follow good hg [.shown o₁, .shown o₂, .shown o₃] (ok.mono y₁₃.after.book) (kk.mono y₁₃.after) y₃.here
    (by simpa only [show U ++ [.message m, .echoed] = U ++ [.message m] ++ [.echoed] by simp, plan_snoc, Plan.after_map] using pth.2.2)
    (by simp) (by simp)
  rw [List.append_assoc] at y₄
  have y := y₁₃.trans y₄
  obtain ⟨c₅, y₅, -, q₅⟩ := group (fun _ => rfl) (fun j => .release (B.num j)) nofun (fun _ => [])
    (fun j o _ _ => o.values = P.map (eval (B.job.com.point j))) (fun _ _ _ _ _ _ z => z) y₄.here fun j hj _ c' x _ e =>
      step_tell e (place_is good kk (y.after.trans x) hj hd _) (fun i => P.map (eval (B.job.com.point i))) rfl nofun
  refine ⟨c₅, B.D, B.heads w, U, P, (a₀.trans (y.trans y₅).after).mono
    (by change 3 * #B.D + (2 * #B.D * 27 + 2 * #B.D * 2 + #B.D + 2 * #B.D * 3 + #B.D) ≤ 69 * #B.D; omega), (y.trans y₅).seeds.trans s₀,
    (Plan.tell.inj e1).1, low.1, ?_, fun j hj => ?_⟩
  · obtain ⟨j, hj⟩ : B.D.Nonempty := card_pos.1 (by have := ok.listed.ok.2.1.trans ok.quorum; omega)
    obtain ⟨_, -, k, hk⟩ := q₃ j hj
    have one : k = 1 := (tallied good c₃ _ hk).trans ((place_begun good c₃.s (x := B.proc w _ sd₂ j) rfl rfl).symm.trans (by
      rw [place_is good kk y₁₃.after hj hd']; exact f2))
    exact lt_of_lt_of_le (one ▸ Nat.one_pos) (List.single_le_sum (fun _ _ => Nat.zero_le _) k
      (List.mem_map.2 ⟨_, (y₄.after.trans y₅.after).old hk, rfl⟩))
  · obtain ⟨o, lg, e⟩ := q₅ j hj
    exact ⟨_, o, _, lg, e, y₅.here j hj, rfl, rfl, rfl, e ▸ List.mem_cons_self⟩

/-- The honest members of `c` run one batch under the name. They open three vectors of an attempt on `m` and send shares of the fourth. The vectors
are those of an accepted attempt, the stock verifier accepts its signature, and the game counts at least one attempt. -/
def Signs (H : Bytes → Out) (E : Rho → Mat) (c : Committee p) (m : Bytes) (o : List (Sent p π)) (s : State p π) (name : Label p π) : Prop :=
  ∃ r rd s1 o₁ o₂ o₃ σ M D heads U, ∃ P : List Fq[X],
  (band.finish H (E name.bare.key.1) name.bare.key.2 s1 rd (muOf H (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) m)).run =
    ([o₁, o₂, o₃, P.map (eval 0)], some σ) ∧ Valid H (name.bare.key.1, E name.bare.key.1) name.bare.key.2 m σ ∧
  (∀ x ∈ P, x.natDegree ≤ c.f) ∧ 0 < (s.first.map (·.2.2)).sum ∧ ∀ j ∈ honest c, ∃ y ∈ o, ∃ x ∈ s.procs,
    y.values = P.map (eval (c.point j)) ∧ x.party = j ∧ x.job = .sign name 0 1 r ∧ x.members.map (·.1) = some M ∧
    .shares ⟨D, heads, U ++ [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃]⟩ y.values ∈ x.said
attribute [local irreducible] Band.Circuit.prepare keyPrepare keyFinish Band.Circuit.finish in
/-- The run to a signature, for two committees of honest members. -/
theorem run_signs {z : Seeds p.N π} (hz : Fine z) (hp : p.rows + 16 ≤ 2 ^ 25) {c₁ c₂ : Committee p} {r r'} (b : Both π c₁ c₂ r)
    (none : p.C ∩ c₂.members = ∅) (q : Quorum c₂ ∅) (room : Room c₂ r' 158703) (hl : 2 * #(honest c₁) + #(honest c₂) ≤ p.procs)
    (ideal : Prop) (enc H E m) : ∃ l : List (Move p π), l.length ≤ 72 * #(honest c₁) + 71 * #(honest c₂) ∧ (∀ mv ∈ l, ∀ i vk, mv ≠ .enrol i vk) ∧
      0 < chance p.C ideal (watch band H E enc l fun o s => ∃ name, Carried E c₁ c₂ s name ∧ Signs H E c₂ m o s name) := by
  obtain ⟨τ₁, o, hκ, ho⟩ := key_tape
  obtain ⟨τ₂, o', rd, o₁, o₂, o₃, o₄, σ, hτ, ho', h10, opens, valid⟩ := sign_tape H E m
  obtain ⟨d₁, d₂, h⟩ := scene hz hp b.ok₁ b.ok₂ τ₁ fun y => nth τ₂ (y - 2944)
  obtain ⟨w, rfl, rfl, rfl, -, t₁, t₂⟩ := h ideal enc zeros
  obtain ⟨c, name, K, a₁, hold, rfl, key, zero, n₁, -, -, car⟩ := carried good b t₁ hκ ho (Cfg.start (H := H) (E := E)) rfl (fun _ => w.spare.1)
    (by simp [none]) (by simp [none]) (by simp [none]) (by rw [Committee.Fit, none]; exact Nat.zero_le _)
  replace opens : (band.finish H (E name.bare.key.1) name.bare.key.2 plainKey.material.s1 rd
      (muOf H (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) m)).run = ([o₁, o₂, o₃, o₄], some σ) := by rw [key]; exact opens
  obtain ⟨c', D, heads, U, P, a₂, -, rfl, low, pos, q⟩ :=
    holders_sign hold r' q room (by omega) ⟨_, _, _, _, rfl⟩ t₂ (by rw [key]; exact hτ) ho' h10 zero opens
  have a₃ := a₂.mono le_rfl (T' := Toward name.record.com) (by rintro _ rfl; nofun)
  obtain ⟨l, e, n, no⟩ := (a₁.trans a₃).log
  replace valid : Valid H (name.bare.key.1, E name.bare.key.1) name.bare.key.2 m σ := by rw [key]; exact valid
  have sg : Signs H E name.record.com m (c'.log.map (·.2)) c'.s name := by
    refine ⟨r', rd, plainKey.material.s1, o₁, o₂, o₃, σ, listing name.record.com c.s.procs.length ∅, D, heads, U, P,
      opens, valid, low, pos, fun j hj => ?_⟩
    obtain ⟨n, y, x, h1, h2, h3, h4⟩ := q j hj
    exact ⟨y, List.mem_map.2 ⟨_, h1, rfl⟩, x, List.mem_of_getElem? h3, h2, h4⟩
  rw [show (Cfg.start : Cfg w band H E).log = [] from rfl, List.nil_append] at e
  refine ⟨c'.log.map (·.1), ?_, fun mv hm => ?_, ?_⟩
  · rw [List.length_map, e]; omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    rw [e] at hy
    exact no y hy
  · exact c'.watch hz ⟨name, car _ _ a₃, sg⟩

/-- Ten parties, of which 8 and 9 are corrupt, with rows for one attempt with wide masks. -/
abbrev long : Setup := ⟨10, 6, 2, 52901, 13, {8, 9}, fun r _ => (r.getD 0).unpair.1⟩
/-- Four members at the points 1 to 4 with threshold 3 and bound 1, and five at odd points with threshold 5 and bound 2. Party 3 is in both. -/
def four : Committee long := ⟨{0, 1, 2, 3}, fun j => ((j.val + 1 : ℕ) : Fq), 3, 1⟩
def five : Committee long := ⟨{3, 4, 5, 6, 7}, fun j => ((2 * j.val + 1 : ℕ) : Fq), 5, 2⟩
theorem four_ok : four.Ok := by
  refine ⟨by decide, by decide, by decide, by decide, fun i _ j _ h => Fin.ext ?_, fun j _ => cast_ne (by omega) (by have := j.2; dsimp at this; omega)⟩
  have := cast_inj (by have := i.2; dsimp at this; omega) (by have := j.2; dsimp at this; omega) h
  omega
theorem five_ok : five.Ok := by
  refine ⟨by decide, by decide, by decide, by decide, fun i _ j _ h => Fin.ext ?_, fun j _ => cast_ne (by omega) (by have := j.2; dsimp at this; omega)⟩
  have := cast_inj (by have := i.2; dsimp at this; omega) (by have := j.2; dsimp at this; omega) h
  omega
theorem room_long {c : Committee long} {r v : ℕ} (hr : r ≤ 52901) (h : #(honest c) - c.f = 3) (hv : v ≤ r * 3) : Room c r v := fun _ _ => by
  simp only [h, Option.getD_some, Nat.unpair_pair, min_eq_right hr, hv]
/-- Witness. With wide masks, honest parties alone draw link keys and make a key at 3 of 4. They move it to a record at 5 of 5 with another
bound and other points. The newcomers store shares of the key's secret, and they sign. -/
theorem signs {z : Seeds long.N π} (hz : Fine z) (hs : 9 ≤ π.slots) (ideal : Prop) (enc H E m) :
    ∃ l : List (Move long π), l.length ≤ 643 ∧ (∀ mv ∈ l, ∀ i vk, mv ≠ .enrol i vk) ∧ 0 < chance long.C ideal (watch band H E enc l
      fun o s => ∃ name, Carried E four five s name ∧ Signs H E five m o s name) := by
  obtain ⟨l, h1, h2⟩ := run_signs hz (by decide) (c₁ := four) (c₂ := five) (r := 4830) (r' := 52901)
    ⟨four_ok, le_rfl, five_ok, by decide, by decide, ⟨by simp, by decide, by decide⟩, room_long (by omega) (by decide) (by omega),
      room_long (by omega) (by decide) (show 1280 * 2 ≤ _ by omega), le_trans (by decide) hs, by decide⟩
    (by decide) ⟨by simp, by decide, by decide⟩ (room_long le_rfl (by decide) (by omega)) (by decide) ideal enc H E m
  exact ⟨l, h1.trans (by decide), h2⟩
/-- The same on the toy primitives, with no premise left. -/
theorem toy_signs (ideal : Prop) (enc H E m) : ∃ l : List (Move long toy), 0 < chance long.C ideal (watch band H E enc l
    fun o s => ∃ name, Carried E four five s name ∧ Signs H E five m o s name) :=
  let ⟨l, _, _, h⟩ := signs (toy_fine (by decide)) le_rfl ideal enc H E m; ⟨l, h⟩
end Gyre.Band.Records.Witness
